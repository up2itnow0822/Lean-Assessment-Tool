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

A working-copy download is an explicit source export. It can include secrets in
proofs, comments and literals. Multi-file exports send the submitted text to the
same loopback server, which writes a flat ZIP in memory and retains no files.
Entries have regular-file permissions and portable, unique names. Report exports
do not include that archive. Review identifiers, snippets and messages for
sensitive information before sharing any report.

The saved-report viewer reads one local JSON file in the browser. It checks
size, nesting and structure, validates against its bundled v1 contract and
renders text without interpreting markup or following links. Saved reports
cannot enable compilation, retrieve source, change local configuration or
supply schemas. The displayed results are unauthenticated. For a release
decision, repeat the assessment against the intended revision. Keep the
original JSON private, including any data outside the visible selection.
See [file limits](docs/saved-reports.md#file-requirements).

## Reporting

Report unexpected execution, unintended file access or report injection privately to the
maintainer through the repository's private security channel if available. Provide version,
platform, minimal non-sensitive reproducer and expected behavior. Avoid including secrets
or proprietary source in reports. Static heuristics and their documented coverage limits
are separate from a failure of the isolation controls above.
