# Security policy

## Scope and trust

Treat programs, comments, names, paths, previous reports and browser input as untrusted.
Protect local files, credentials and the reliability of the findings. The user controls
the installed tool, local interpreter, command line, configuration and trusted toolchain.
A quality assessment does not certify security.

## Required properties

| Threat | Control |
| --- | --- |
| Spoofed local requests | Loopback-only server, exact host and same-origin write checks |
| Tampering with user files | Read-only scanning and new output paths, no project code loading by default |
| Repudiation of assessed state | Versioned reports, stable rule identifiers and recorded evidence source |
| Information disclosure | Local processing, inert output, no analytics or remote assets |
| Resource exhaustion | Bounded reads and request sizes, explicit failures and compiler timeout |
| Unexpected code execution | Source mode never runs Lean, Lake or project scripts. Trusted mode is CLI-only and opt-in |

Lean can run arbitrary IO during imports, macros, elaboration and evaluation. Use trusted
mode only when you would build the entire project and its dependencies on that machine.
A subprocess timeout is not a sandbox. Do not enable it for an untrusted pull request.
Review findings about unsafe constructs, external calls and control characters in context.

Treat a folder selection as permission for the browser to enumerate its
contents. Select a directory you control. Browser file pickers do not reliably
identify symlinks. Use the CLI for descriptor-based path checks on supported
systems. The app filters folder metadata before reading source. It omits the
selected root name and submits only relative labels and text for assessment.
A request cannot specify a filesystem root, compiler flag or configuration.
The server treats every label as data and never opens the named path.

A working-copy download is an explicit source export. It can include secrets
in proofs, comments and literals. Source ZIPs are made in memory on the same
loopback server and contain regular files only. Individual selections have
flat names. Explicit folder selections retain safe relative paths. Validation
checks each component and rejects case and Unicode aliases, conflicting parent
names and file versus directory collisions. No extraction occurs. Inspect the
contents before copying into another directory. Report exports omit the source
archive. Review paths, identifiers, snippets and messages before sharing.

The saved-report viewer reads one local JSON file in the browser. It checks
size, nesting and structure, validates against its bundled v1 contract and
renders text without interpreting markup or following links. Saved reports
cannot enable compilation, retrieve source, change local configuration or
supply schemas. The displayed results are unauthenticated. For a release
decision, repeat the assessment against the intended revision. Keep the
original JSON private, including any data outside the visible selection.
The optional move key is a deterministic digest of projected program
tokens, including literals, and observation metadata. It enables tentative
cross-file matches. Like other stable identifiers it can reveal repetition
or let a recipient confirm a guess about a small program. It provides no
confidentiality or authentication. Treat reports, project paths and active
policy filters as sensitive. Source excerpts still mask literal values.
See [file limits](docs/saved-reports.md#file-requirements).

## Reporting

Report unexpected execution, unintended file access or report injection privately to the
maintainer through the repository's private security channel if available. Provide version,
platform, minimal non-sensitive reproducer and expected behavior. Avoid including secrets
or proprietary source in reports. Static heuristics and their documented coverage limits
are separate from a failure of the isolation controls above.
