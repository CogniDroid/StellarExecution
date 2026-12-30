# StellarExecution

These are my proofs in [Lean 4](https://lean-lang.org) for my document *Before and Together: Execution Order in Stellar Resolution*.

The document asks when a constellation of stellar resolution, run in two stages, gives the same result as run all at once. The proofs here cover:

- the order of fusion without variables, without and with copies of stars (`FusionOrder`, `FusionCopies`);
- a late clash of unification, where the order matters without any competition (`LateClash`);
- the order of fusion with variables, for constellations without loops, with Robinson's unification (`FusionVariables`, `RobinsonUnifier`);
- loops and copies of stars, following Boris Eng's definition of execution: under two conditions, no lost partner and no vanished partner, the two runs make the same diagrams and their results agree up to renaming of variables, with or without competition (`FusionLoops`);
- a condition both needed and enough in place of the two: a free ray is stranded when its original ray has a partner all at once; when no ray of the first stage has possible partners on both sides, which holds by itself staged by colours, a diagram is correct and saturated exactly when its pieces and its second-stage diagram are and it leaves no ray stranded (`StrandedRays`);
- the multiplicities, which agree up to the symmetries of the pieces (`PieceSymmetry`, `SkeletonBridge`, `StagedCut`);
- Girard's own reading, a diagram kept when it leaves no active ray free, where the two conditions are not needed, and trees (`GirardReading`, `TreeCut`).

Core Lean 4 only (v4.36.0), no Mathlib.

Some results of the document are proved only by hand or checked by a computer search; the document says which. Lean checks what is stated here, not the readings around it.

These files were first written in FourSidedCalculus. They are kept here because they are not about the four-sided calculus.

## License

Apache License 2.0; see `LICENSE`.
