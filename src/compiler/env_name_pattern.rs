use std::str::FromStr;

use regex::Regex;

/// Names of the environment variables a program may read: a regex that has to match the whole name.
///
/// Set it with [`CompileConfig::set_custom`](super::CompileConfig::set_custom). Without it, a
/// program cannot read any environment variable.
#[derive(Clone, Debug)]
pub struct EnvNamePattern {
    pattern: String,
    whole_name: Regex,
}

impl EnvNamePattern {
    /// Allows every name, for tools run by whoever owns the environment. Unlike `.+`, it also allows
    /// the empty name, so that looking it up fails as not found.
    ///
    /// # Panics
    /// Never: the pattern is a valid regex.
    #[must_use]
    pub fn any() -> Self {
        ".*".parse().expect("valid regex")
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.pattern
    }

    #[must_use]
    pub fn allows(&self, name: &str) -> bool {
        self.whole_name.is_match(name)
    }
}

impl FromStr for EnvNamePattern {
    type Err = String;

    fn from_str(pattern: &str) -> Result<Self, Self::Err> {
        if pattern.is_empty() {
            Err("pattern is empty".to_string())
        } else {
            // Parsed alone first, so that unbalanced parentheses cannot escape the anchored group.
            Regex::new(pattern)
                .and_then(|_| Regex::new(&format!(r"\A(?:{pattern})\z")))
                .map(|whole_name| Self {
                    pattern: pattern.to_owned(),
                    whole_name,
                })
                .map_err(|error| error.to_string())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::EnvNamePattern;

    #[test]
    fn allows_only_names_it_matches_in_full() {
        let names = [
            "FOO_123",
            "BAR",
            "testFOO_123",
            "testBAR",
            "BAR_2",
            "FOO_",
            "foo_123",
        ];
        for pattern in ["FOO_.+|BAR", "^FOO_.+$|^BAR$"] {
            let allowed = pattern.parse::<EnvNamePattern>().unwrap();
            assert_eq!(
                names
                    .into_iter()
                    .filter(|name| allowed.allows(name))
                    .collect::<Vec<_>>(),
                vec!["FOO_123", "BAR"],
                "{pattern}"
            );
        }
    }

    #[test]
    fn flags_and_escapes_apply_to_the_pattern_only() {
        for (pattern, allowed, refused) in [
            ("(?i)foo", "FOO", "FOO_1"),
            ("(?x) FOO \\# 1", "FOO#1", "FOO"),
            ("(?x) FOO # comment\n", "FOO", "FOO_1"),
            ("FOO[#]1", "FOO#1", "FOO"),
        ] {
            let pattern_ = pattern.parse::<EnvNamePattern>().unwrap();
            assert!(pattern_.allows(allowed), "{pattern:?} allows {allowed}");
            assert!(!pattern_.allows(refused), "{pattern:?} refuses {refused}");
        }
    }

    #[test]
    fn empty_or_invalid_pattern_is_refused() {
        assert_eq!(
            "".parse::<EnvNamePattern>().err(),
            Some("pattern is empty".to_string())
        );
        for (pattern, reason) in [
            ("FOO_(", "unclosed group"),
            ("FOO)|(?:.+", "unopened group"),
        ] {
            let error = pattern.parse::<EnvNamePattern>().unwrap_err();
            assert!(error.contains(reason), "{pattern}: {error}");
        }
    }
}
