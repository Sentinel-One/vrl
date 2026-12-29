use crate::compiler::prelude::*;
use crate::compiler::EnvNamePattern;
use indoc::indoc;

fn get_env_var(value: Value, allowed: Option<&EnvNamePattern>) -> Resolved {
    let name = value.try_bytes_utf8_lossy()?;
    if allowed.is_some_and(|allowed| allowed.allows(&name)) {
        std::env::var(name.as_ref())
            .map(Into::into)
            .map_err(|e| e.to_string().into())
    } else {
        Err(format!("environment variable not allowed: {name:?}").into())
    }
}

#[derive(Clone, Copy, Debug)]
pub struct GetEnvVar;

impl Function for GetEnvVar {
    fn identifier(&self) -> &'static str {
        "get_env_var"
    }

    fn summary(&self) -> &'static str {
        "Get the value of an environment variable"
    }

    fn usage(&self) -> &'static str {
        indoc! {"
            Returns the value of the environment variable `name`.

            The host decides which variables a program may read. Reading a variable the host does
            not allow is a runtime error, whether or not the variable is set, so a default can be
            supplied with `??`: `get_env_var(\"FOO\") ?? \"bar\"`. When the host sets no restriction,
            no variable can be read.
        "}
    }

    fn parameters(&self) -> &'static [Parameter] {
        &[Parameter {
            keyword: "name",
            kind: kind::BYTES,
            required: true,
        }]
    }

    fn examples(&self) -> &'static [Example] {
        &[Example {
            title: "home",
            source: r#"get_env_var!("HOME") != """#,
            result: Ok("true"),
        }]
    }

    fn compile(
        &self,
        _state: &state::TypeState,
        ctx: &mut FunctionCompileContext,
        arguments: ArgumentList,
    ) -> Compiled {
        let name = arguments.required("name");

        let allowed = ctx.get_external_context::<EnvNamePattern>().cloned();

        Ok(GetEnvVarFn { name, allowed }.as_expr())
    }
}

#[derive(Debug, Clone)]
struct GetEnvVarFn {
    name: Box<dyn Expression>,
    allowed: Option<EnvNamePattern>,
}

impl FunctionExpression for GetEnvVarFn {
    fn resolve(&self, ctx: &mut Context) -> Resolved {
        let value = self.name.resolve(ctx)?;
        get_env_var(value, self.allowed.as_ref())
    }

    fn type_def(&self, _: &state::TypeState) -> TypeDef {
        TypeDef::bytes().fallible()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::{compile_with_external, CompileConfig, TimeZone};
    use crate::value;

    test_function![
        get_env_var => GetEnvVar;

        before_each => {
            std::env::set_var("VAR2", "var");
        }

        doesnt_exist {
            args: func_args![name: "VAR1"],
            want: Err("environment variable not found"),
            tdef: TypeDef::bytes().fallible(),
        }

        exists {
            args: func_args![name: "VAR2"],
            want: Ok(value!("var")),
            tdef: TypeDef::bytes().fallible(),
        }

        invalid1 {
            args: func_args![name: "="],
            want: Err("environment variable not found"),
            tdef: TypeDef::bytes().fallible(),
        }

        invalid2 {
            args: func_args![name: ""],
            want: Err("environment variable not found"),
            tdef: TypeDef::bytes().fallible(),
        }

        invalid3 {
            args: func_args![name: "a=b"],
            want: Err("environment variable not found"),
            tdef: TypeDef::bytes().fallible(),
        }
    ];

    fn run(source: &str, allowed: Option<&str>) -> Resolved {
        let mut config = CompileConfig::default();
        if let Some(pattern) = allowed {
            config.set_custom(pattern.parse::<EnvNamePattern>().unwrap());
        }
        let program = compile_with_external(
            source,
            &crate::stdlib::all(),
            &state::ExternalEnv::default(),
            config,
        )
        .expect("a disallowed name must not fail compilation")
        .program;
        let mut target = value!({ "name": "PATH" });
        let mut state = state::RuntimeState::default();
        let tz = TimeZone::default();
        program.resolve(&mut Context::new(&mut target, &mut state, &tz))
    }

    #[test]
    fn variable_outside_pattern_is_refused_whether_set_or_not_and_for_computed_names() {
        for (source, name) in [
            (r#"get_env_var!("PATH")"#, "PATH"),
            (r#"get_env_var!("FOO_UNSET")"#, "FOO_UNSET"),
            (r"get_env_var!(string!(.name))", "PATH"),
        ] {
            let error = run(source, Some("BAR_.+")).unwrap_err().to_string();
            assert!(
                error.contains(&format!("environment variable not allowed: {name:?}")),
                "{source}: {error}"
            );
        }
    }

    #[test]
    fn every_variable_is_refused_when_no_pattern_is_configured() {
        let error = run(r#"get_env_var!("PATH")"#, None)
            .unwrap_err()
            .to_string();
        assert!(
            error.contains(r#"environment variable not allowed: "PATH""#),
            "{error}"
        );
    }

    #[test]
    fn default_is_used_for_variable_outside_pattern() {
        for allowed in [None, Some("BAR_.+")] {
            assert_eq!(
                run(r#"get_env_var("PATH") ?? "bar""#, allowed),
                Ok(value!("bar"))
            );
        }
    }

    #[test]
    fn variable_matching_pattern_is_read() {
        let path = std::env::var("PATH").expect("PATH must be set for this test");
        assert_eq!(
            run(r#"get_env_var("PATH") ?? "bar""#, Some("PATH")),
            Ok(value!(path))
        );
    }
}
