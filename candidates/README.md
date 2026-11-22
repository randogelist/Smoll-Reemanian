# Candidate admission contract

No accepted global candidate is currently installed.

To submit a candidate, add `candidates/Accepted.lean` importing the appropriate
Smoll-Reemanian module and defining `SmollReemanian.Accepted.nativeRH` with exact
type `_root_.RiemannHypothesis`.

Supply the missing mathematical input in that file or in reviewed project
modules. Valid routes include an independently proved actual positive
realization, an actual uniformly propagating flux, or a raw packet with a proved
checker acceptance. Naming a proof field does not supply its inhabitant.

The external runner compiles the candidate, checks its exact closed type in a
second fresh Lean invocation, and audits transitive axioms. No `sorry`, added
axioms or non-kernel proof shortcuts are admitted.

A missing candidate is OPEN. A failed candidate is REJECTED. A successful
conditional suite is not candidate acceptance. The reserved closure signal
belongs exclusively to a verified closed native RH proof.
