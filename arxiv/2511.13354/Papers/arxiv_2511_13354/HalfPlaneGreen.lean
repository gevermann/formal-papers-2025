module

public import Papers.arxiv_2511_13354.HalfPlaneGreen.ImageAndPDE
public import Papers.arxiv_2511_13354.HalfPlaneGreen.BoundaryAndLimits
public import Papers.arxiv_2511_13354.HalfPlaneGreen.Witnesses

/-!
# Anti-Plane 1D Hexagonal Quasicrystal Half-Plane Green's Function and Uncoupled Limit

Re-export module for Section 3.2 (`\label{sec3-2}`, lines 247–287: `\eqref{eq12-3}`,
`\eqref{eq6-1}`, Remark `\ref{rem1}`, `\eqref{eq12-r}`, `\eqref{eq12-g}`) of Tsviatko V. Rangelov,
George D. Manolis, and Petia S. Dineva, *"Half-plane Green\`s function for anti-plane elastic 1D
hexagonal QCs"* (`arXiv:2511.13354`, CC0 1.0):
1. Lower half-plane `ℝ²_-`, boundary `{x | x₂ = 0}`, reflection `qcImagePoint`, correction matrix
   `y` (`\eqref{eq6-1}`), half-plane Green's matrix `g* = v* + y`, smoothness, classical and
   distributional/set-integral PDEs, and fundamental-solution superposition
   (`Papers.arxiv_2511_13354.HalfPlaneGreen.ImageAndPDE`);
2. Normal-derivative cancellation, traction-free boundary conditions on `x₂ = 0`
   (`\eqref{eq12-3}`), uncoupled `R₃ = 0` specializations (`qcIsoFundSol`, `qcIsoHalfPlaneGreen`,
   Remark `\ref{rem1}`, `\eqref{eq12-r}`, `\eqref{eq12-g}`), and physical `R₃ → 0⁺` convergence
   (`Papers.arxiv_2511_13354.HalfPlaneGreen.BoundaryAndLimits`);
3. Concrete `(4, 1, 3)` non-uniqueness and half-plane witnesses (`qcFundSol_nonunique_witness`,
   `qcHalfPlaneGreen_witness`) (`Papers.arxiv_2511_13354.HalfPlaneGreen.Witnesses`).
-/
