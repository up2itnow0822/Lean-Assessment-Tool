"""Track the lifetimes and ordering of Lean section parameters."""

from __future__ import annotations

from dataclasses import dataclass, field

from .model import Token
from .names import Parameter, Variable
from .syntax import Command

Variables = dict[str, list[Variable]]
WRAPPERS = {"variable", "set_option", "open", "attribute", "include", "omit"}

# Only use directly recognizable operations. An instance in scope may
# never become a parameter, even if its type variable occurs in a signature.
USES = {
    "Inhabited": {"default", "Inhabited.default"},
    "BEq": {"==", "!=", "BEq.beq", "bne"},
    "Hashable": {"hash", "Hashable.hash"},
    "Ord": {"compare", "Ord.compare"},
    "Monad": {"pure", "Pure.pure", "bind", "Bind.bind", ">>=", "do", "return"},
}


@dataclass(frozen=True, slots=True)
class Instance:
    depth: int
    position: int
    label: str
    dependencies: tuple[str, ...]


@dataclass
class SectionSlots:
    """Store only the bindings that a subsequent command must restore."""

    changed: list[str] = field(default_factory=list)
    instances: list[Instance] = field(default_factory=list)
    temporary: int = 0
    pending: bool = False

    def _restore(self, variables: Variables) -> None:
        for key in reversed(self.changed):
            variables[key].pop()
            if not variables[key]:
                variables.pop(key)
        self.changed.clear()
        for _ in range(self.temporary):
            self.instances.pop()
        self.temporary = 0

    def advance(self, variables: Variables, cmd: Command, depth: int) -> None:
        if (not self.pending or cmd.kind == "end") and (self.changed or self.temporary):
            self._restore(variables)
        self.pending = cmd.kind in WRAPPERS and cmd.tokens[-1].value == "in"
        if cmd.kind == "end":
            while self.instances and self.instances[-1].depth > depth:
                self.instances.pop()

    def push(self, variables: Variables, key: str, binding: Variable) -> None:
        variables.setdefault(key, []).append(binding)
        if self.pending:
            self.changed.append(key)

    def anonymous(self, depth: int, domain: list[Token], deps: tuple[str, ...]) -> None:
        label = domain[0].value.removeprefix("_root_.")
        if deps and len(self.instances) < 192:
            self.instances.append(Instance(depth, domain[0].start, label, deps))
            self.temporary += int(self.pending)

    def ordered(
        self,
        variables: Variables,
        used: set[str],
        body: list[Token],
        required: set[tuple[str, str]],
    ) -> list[Parameter]:
        slots: list[tuple[int, Parameter]] = []
        for key in variables:
            if key in used:
                var = variables[key][-1]
                param = Parameter(
                    key,
                    var.proof,
                    implicit=var.implicit,
                    generalized=True,
                    defaulted=var.defaulted,
                    domain=var.domain,
                    initializer=var.declaration.initializer,
                )
                slots.append((var.position, param))
        if self.instances:
            words = {t.value for t in body}
            for inst in self.instances:
                declared = any((inst.label, key) in required for key in inst.dependencies)
                active = words.intersection(USES.get(inst.label, ()))
                if used.issuperset(inst.dependencies) and (active or declared):
                    slots.append((inst.position, Parameter("_", None, True, generalized=True)))
        return [param for _, param in sorted(slots, key=lambda pair: pair[0])]
