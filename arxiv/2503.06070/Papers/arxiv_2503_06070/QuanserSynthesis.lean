module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Esmzad, Farnaz Adib Yaghmaie,
   Hamidreza Modares, "Natural Gradient Descent for Control", arXiv:2503.06070 (v1),
   https://arxiv.org/abs/2503.06070. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06070.QuanserBenchmark

/-!
# Quanser QUBE-Servo 2 Natural Gradient Descent Controller Synthesis and Instability

This module complements `Papers.arxiv_2503_06070.QuanserBenchmark` by verifying directly on the
4-state Quanser QUBE-Servo 2 rotary inverted pendulum plant `(quanserA, quanserB)` from Section 5
(`arXiv:2503.06070v1`, lines 438–490) that:

1. **Open-loop instability** (`not_isSchurStable_quanserA`): the open-loop linearized upright
   equilibrium matrix `quanserA` is not Schur stable (`¬ quanserA.IsSchurStable`), witnessed via an
   explicit forward-invariant expanding cone on `Fin 4 → ℝ`.
2. **Exact LMI controller synthesis across all paper step sizes** (`isNaturalGdLmiSolution_quanser`,
   `exists_quanser_naturalGdLmiSolution`): for `quanserLambda = 0.99` and every step size
   `α ∈ {0.01, 0.018, 0.025}` (`quanserAlphaValues i`, `i : Fin 3`), there exist explicit
   positive-definite disturbance covariance `quanserW`, inverse Lyapunov matrix `quanserY`,
   state-feedback variable `quanserF`, stationary covariance `quanserSig α`, and coupling matrix
   `quanserM` satisfying `IsNaturalGdLmiSolution quanserA quanserB quanserW α quanserLambda
   quanserY quanserF (quanserSig α) quanserM` as well as all conclusions of Theorems 1 and 2.

## Main declarations

- `Papers.arxiv_2503_06070.not_isSchurStable_quanserA`.
- `Papers.arxiv_2503_06070.quanserY`, `Papers.arxiv_2503_06070.quanserF`,
  `Papers.arxiv_2503_06070.quanserZ`, `Papers.arxiv_2503_06070.quanserSig`,
  `Papers.arxiv_2503_06070.quanserW`, `Papers.arxiv_2503_06070.quanserM`.
- `Papers.arxiv_2503_06070.posDef_quanserY`, `Papers.arxiv_2503_06070.posDef_quanserW`,
  `Papers.arxiv_2503_06070.posDef_quanserSig`,
  `Papers.arxiv_2503_06070.isNaturalGdLmiSolution_quanser`,
  `Papers.arxiv_2503_06070.exists_quanser_naturalGdLmiSolution`.

## Source correspondence

- `ifacconf.tex` (`arXiv:2503.06070v1`), Section 5
  (`\label{sec:simulations}`, lines 438–490): `not_isSchurStable_quanserA`,
  `isNaturalGdLmiSolution_quanser`, `exists_quanser_naturalGdLmiSolution`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_06070

noncomputable section

open Filter Matrix
open scoped Topology

section QuanserSynthesis

/-- Open-loop instability of the 4-state Quanser QUBE-Servo 2 rotary inverted pendulum
linearized around its upright equilibrium (`¬ quanserA.IsSchurStable`): the forward-invariant
cone `1 ≤ x 1`, `5 * x 1 ≤ x 2 ≤ 7 * x 1`, `12 * x 1 ≤ x 3 ≤ 14 * x 1`
traps the trajectory starting from `![0, 1, 5, 12]` above `1` in coordinate `1`. -/
theorem not_isSchurStable_quanserA : ¬ quanserA.IsSchurStable := by
  let x₀ : Fin 4 → ℝ := ![(0 : ℝ), 1, 5, 12]
  have hinv : ∀ k : ℕ,
      1 ≤ ((quanserA ^ k) *ᵥ x₀) 1 ∧
        5 * ((quanserA ^ k) *ᵥ x₀) 1 ≤ ((quanserA ^ k) *ᵥ x₀) 2 ∧
        ((quanserA ^ k) *ᵥ x₀) 2 ≤ 7 * ((quanserA ^ k) *ᵥ x₀) 1 ∧
        12 * ((quanserA ^ k) *ᵥ x₀) 1 ≤ ((quanserA ^ k) *ᵥ x₀) 3 ∧
        ((quanserA ^ k) *ᵥ x₀) 3 ≤ 14 * ((quanserA ^ k) *ᵥ x₀) 1 := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_mulVec, x₀, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.tail_cons]
      norm_num
    | succ k ih =>
      rcases ih with ⟨hx1, hx2l, hx2u, hx3l, hx3u⟩
      have hstep : (quanserA ^ (k + 1)) *ᵥ x₀ = quanserA *ᵥ ((quanserA ^ k) *ᵥ x₀) := by
        rw [pow_succ', mulVec_mulVec]
      rw [hstep]
      have h1 : (quanserA *ᵥ ((quanserA ^ k) *ᵥ x₀)) 1 =
          (1.012 : ℝ) * ((quanserA ^ k) *ᵥ x₀) 1 +
            (-0.0006 : ℝ) * ((quanserA ^ k) *ᵥ x₀) 2 +
            (0.01 : ℝ) * ((quanserA ^ k) *ᵥ x₀) 3 := by
        simp [quanserA_def, mulVec, dotProduct, Fin.sum_univ_four]
      have h2 : (quanserA *ᵥ ((quanserA ^ k) *ᵥ x₀)) 2 =
          (1.43 : ℝ) * ((quanserA ^ k) *ᵥ x₀) 1 +
            (0.89 : ℝ) * ((quanserA ^ k) *ᵥ x₀) 2 +
            (0.0026 : ℝ) * ((quanserA ^ k) *ᵥ x₀) 3 := by
        simp [quanserA_def, mulVec, dotProduct, Fin.sum_univ_four]
      have h3 : (quanserA *ᵥ ((quanserA ^ k) *ᵥ x₀)) 3 =
          (2.55 : ℝ) * ((quanserA ^ k) *ᵥ x₀) 1 +
            (-0.12 : ℝ) * ((quanserA ^ k) *ᵥ x₀) 2 +
            ((quanserA ^ k) *ᵥ x₀) 3 := by
        simp [quanserA_def, mulVec, dotProduct, Fin.sum_univ_four]
        norm_num
      rw [h1, h2, h3]
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  intro hstable
  rw [Matrix.isSchurStable_iff] at hstable
  have hcont : Continuous (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ (M *ᵥ x₀) 1) := by
    have hfun : (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ (M *ᵥ x₀) 1) =
        fun M ↦ M 1 0 * x₀ 0 + M 1 1 * x₀ 1 + M 1 2 * x₀ 2 + M 1 3 * x₀ 3 := by
      funext M
      simp [mulVec, dotProduct, Fin.sum_univ_four]
    rw [hfun]
    fun_prop
  have hlim : Tendsto (fun k : ℕ ↦ ((quanserA ^ k) *ᵥ x₀) 1) atTop (𝓝 0) := by
    simpa [Function.comp_def, zero_mulVec] using (hcont.tendsto 0).comp hstable
  have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto' hlim fun k ↦ (hinv k).1
  linarith

private theorem injective_vecMul_of_unitLowerTriangular
    {L : Matrix (Fin 4) (Fin 4) ℝ}
    (hdiag : ∀ i, L i i = 1) (hupper : ∀ i j, i < j → L i j = 0) :
    Function.Injective (fun v ↦ v ᵥ* L) := by
  intro v w hvw
  have col3 : (v ᵥ* L) 3 = (w ᵥ* L) 3 := congr_fun hvw 3
  have col2 : (v ᵥ* L) 2 = (w ᵥ* L) 2 := congr_fun hvw 2
  have col1 : (v ᵥ* L) 1 = (w ᵥ* L) 1 := congr_fun hvw 1
  have col0 : (v ᵥ* L) 0 = (w ᵥ* L) 0 := congr_fun hvw 0
  simp only [vecMul, dotProduct, Fin.sum_univ_four] at col0 col1 col2 col3
  have h01 : L 0 1 = 0 := hupper 0 1 (by decide)
  have h02 : L 0 2 = 0 := hupper 0 2 (by decide)
  have h03 : L 0 3 = 0 := hupper 0 3 (by decide)
  have h12 : L 1 2 = 0 := hupper 1 2 (by decide)
  have h13 : L 1 3 = 0 := hupper 1 3 (by decide)
  have h23 : L 2 3 = 0 := hupper 2 3 (by decide)
  have hd0 : L 0 0 = 1 := hdiag 0
  have hd1 : L 1 1 = 1 := hdiag 1
  have hd2 : L 2 2 = 1 := hdiag 2
  have hd3 : L 3 3 = 1 := hdiag 3
  rw [h03, h13, h23, hd3] at col3
  have hv3 : v 3 = w 3 := by linarith
  rw [h02, h12, hd2, hv3] at col2
  have hv2 : v 2 = w 2 := by linarith
  rw [h01, hd1, hv2, hv3] at col1
  have hv1 : v 1 = w 1 := by linarith
  rw [hd0, hv1, hv2, hv3] at col0
  have hv0 : v 0 = w 0 := by linarith
  ext i
  fin_cases i <;> assumption

private lemma mul_diagonal_mul_transpose_apply {L : Matrix (Fin 4) (Fin 4) ℝ}
    {d : Fin 4 → ℝ} (i j : Fin 4) :
    (L * Matrix.diagonal d * Lᵀ) i j =
      L i 0 * d 0 * L j 0 + L i 1 * d 1 * L j 1 + L i 2 * d 2 * L j 2 + L i 3 * d 3 * L j 3 := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Fin.sum_univ_four,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_add]

private theorem posDef_of_ldlt {M L : Matrix (Fin 4) (Fin 4) ℝ} {d : Fin 4 → ℝ}
    (hdiag : ∀ i, L i i = 1) (hupper : ∀ i j, i < j → L i j = 0)
    (hd : ∀ i, 0 < d i)
    (hEq : ∀ i j : Fin 4,
      L i 0 * d 0 * L j 0 + L i 1 * d 1 * L j 1 + L i 2 * d 2 * L j 2 + L i 3 * d 3 * L j 3 =
        M i j) : M.PosDef := by
  have hmat : L * Matrix.diagonal d * Lᵀ = M := by
    ext i j
    rw [mul_diagonal_mul_transpose_apply, hEq i j]
  have hD : (Matrix.diagonal d).PosDef := Matrix.posDef_diagonal_iff.mpr hd
  have hinj : Function.Injective (fun v ↦ v ᵥ* L) :=
    injective_vecMul_of_unitLowerTriangular hdiag hupper
  simpa only [conjTranspose_eq_transpose_of_trivial, hmat] using
    hD.mul_mul_conjTranspose_same hinj

/-- Positive-definite inverse Lyapunov matrix $Y \in \mathbb{R}^{4 \times 4}$ ($P = Y^{-1}$)
synthesized for the 4-state Quanser QUBE-Servo 2 rotary inverted pendulum benchmark (Section 5). -/
def quanserY : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(3064 : ℝ), (-31878203 / 63750 : ℝ), (-121526873 / 12750 : ℝ), (2103 : ℝ)],
      ![(-31878203 / 63750 : ℝ), (343 : ℝ), (2144 : ℝ), (-3059 : ℝ)],
      ![(-121526873 / 12750 : ℝ), (2144 : ℝ), (96500914 / 1875 : ℝ), (3059 : ℝ)],
      ![(2103 : ℝ), (-3059 : ℝ), (3059 : ℝ), (2098999 / 50 : ℝ)]]

/-- State-feedback synthesis variable $F = K Y \in \mathbb{R}^{1 \times 4}$ for the 4-state
Quanser QUBE-Servo 2 rotary inverted pendulum benchmark (Section 5). -/
def quanserF : Matrix (Fin 1) (Fin 4) ℝ :=
  Matrix.of ![![(2358719 / 8500 : ℝ), (-518 : ℝ), (-28521987 / 2500 : ℝ), (-3061 : ℝ)]]

/-- Positive-definite scaled covariance matrix $Z = 2 \alpha \Sigma \in \mathbb{R}^{4 \times 4}$
solving $A Y + B F = Y - Z$ for the 4-state Quanser QUBE-Servo 2 plant (Section 5). -/
def quanserZ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(19673389903 / 212500000 : ℝ), (-214143 / 10000 : ℝ), (-177023003 / 375000 : ℝ),
    (369 / 400 : ℝ)],
      ![(-214143 / 10000 : ℝ), (72509 / 2500 : ℝ), (9717 / 5000 : ℝ), (-37391 / 100 : ℝ)],
      ![(-177023003 / 375000 : ℝ), (9717 / 5000 : ℝ), (3023900647 / 375000 : ℝ),
        (1517748013 / 250000 : ℝ)],
      ![(369 / 400 : ℝ), (-37391 / 100 : ℝ), (1517748013 / 250000 : ℝ), (48031 / 5 : ℝ)]]

/-- Positive-definite additive process noise covariance $W \in \mathbb{R}^{4 \times 4}$ for the
4-state Quanser QUBE-Servo 2 rotary inverted pendulum benchmark (Section 5). -/
def quanserW : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(22130279376303448211052630607 / 23906250000000000000000000 : ℝ),
    (-23204862394507226867032093 / 108375000000000000000000 : ℝ),
      (-266432369635443701010506303 / 56445312500000000000000 : ℝ),
        (19384525092564979602709 / 2125000000000000000000 : ℝ)],
      ![(-23204862394507226867032093 / 108375000000000000000000 : ℝ),
        (75435209679188256255587 / 260100000000000000000 : ℝ),
          (4189329081017740352651 / 216750000000000000000 : ℝ),
            (-158907702826624522264539 / 42500000000000000000 : ℝ)],
      ![(-266432369635443701010506303 / 56445312500000000000000 : ℝ),
        (4189329081017740352651 / 216750000000000000000 : ℝ),
          (13108287497471486342633030723 / 162562500000000000000000 : ℝ),
            (24189209776067003601264547 / 398437500000000000000 : ℝ)],
      ![(19384525092564979602709 / 2125000000000000000000 : ℝ),
        (-158907702826624522264539 / 42500000000000000000 : ℝ),
          (24189209776067003601264547 / 398437500000000000000 : ℝ),
            (3001904101182320818205603 / 31250000000000000000 : ℝ)]]

/-- Stationary covariance matrix $\Sigma(\alpha) = \frac{1}{2\alpha} Z \in \mathbb{R}^{4 \times 4}$
for the 4-state Quanser QUBE-Servo 2 benchmark at step size $\alpha > 0$ (Section 5). -/
def quanserSig (α : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / (2 * α)) • quanserZ

/-- Positive-definite coupling matrix $M = 10^9 I_4 \in \mathbb{R}^{4 \times 4}$ for the 4-state
Quanser QUBE-Servo 2 LMI system (17a)–(17d) (Section 5). -/
def quanserM : Matrix (Fin 4) (Fin 4) ℝ :=
  (1000000000 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)

private def quanserYInv : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(8829470903213283356250000 / 1680975615283110679204621151 : ℝ),
    (-82387351890802191964552500 / 1680975615283110679204621151 : ℝ),
      (5474062284693928094531250 / 1680975615283110679204621151 : ℝ),
        (-6844606483192706765437500 / 1680975615283110679204621151 : ℝ)],
      ![(-82387351890802191964552500 / 1680975615283110679204621151 : ℝ),
        (924795793376212579637296875 / 1680975615283110679204621151 : ℝ),
          (-58285643639499271342678125 / 1680975615283110679204621151 : ℝ),
            (75762463842465374253375000 / 1680975615283110679204621151 : ℝ)],
      ![(5474062284693928094531250 / 1680975615283110679204621151 : ℝ),
        (-58285643639499271342678125 / 1680975615283110679204621151 : ℝ),
          (3759493932257081377891875 / 1680975615283110679204621151 : ℝ),
            (-4795334081071835045062500 / 1680975615283110679204621151 : ℝ)],
      ![(-6844606483192706765437500 / 1680975615283110679204621151 : ℝ),
        (75762463842465374253375000 / 1680975615283110679204621151 : ℝ),
          (-4795334081071835045062500 / 1680975615283110679204621151 : ℝ),
            (6253016006618814402742450 / 1680975615283110679204621151 : ℝ)]]

private def quanserSStab : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![(257440798318042002108992769362545022413 /
          1714595127588772892788713574020000000 : ℝ),
        (-20132306736902132816052205470926552737 /
          535810977371491528996472991881250000 : ℝ),
        (-3359252617879842240612883733246451666829 /
          4286487818971932231971783935050000000 : ℝ),
        (135316844605507053628919664943948811 /
          5253048797759720872514441096875000 : ℝ)],
      ![(-20132306736902132816052205470926552737 /
          535810977371491528996472991881250000 : ℝ),
        (3443280614119045195608905307761639 /
          67239024611324427168184846040000 : ℝ),
        (5810256334439286867960515357089747 /
          210121951910388834900577643875000 : ℝ),
        (-536811678712482846333672753979385613 /
          840487807641555339602310575500000 : ℝ)],
      ![(-3359252617879842240612883733246451666829 /
          4286487818971932231971783935050000000 : ℝ),
        (5810256334439286867960515357089747 /
          210121951910388834900577643875000 : ℝ),
        (79466171141065722842940514092620793892757 /
          6303658557311665047017329316250000000 : ℝ),
        (380541314974395813575848360948589531063 /
          42024390382077766980115528775000000 : ℝ)],
      ![(135316844605507053628919664943948811 /
          5253048797759720872514441096875000 : ℝ),
        (-536811678712482846333672753979385613 /
          840487807641555339602310575500000 : ℝ),
        (380541314974395813575848360948589531063 /
          42024390382077766980115528775000000 : ℝ),
        (2567039327380676362260172681583196954537 /
          168097561528311067920462115100000000 : ℝ)]]

private def quanserMCoup : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(3762322637293927737533 / 2032031250000000000 : ℝ),
    (-9100470338075023 / 21250000000000 : ℝ), (-28211503919933296541 / 2988281250000000 : ℝ),
      (1171909860615883 / 63750000000000 : ℝ)],
      ![(-9100470338075023 / 21250000000000 : ℝ),
        (2357390657337257865791 / 4064062500000000000 : ℝ),
          (31505840067894327281 / 812812500000000000 : ℝ),
            (-79454557934504261 / 10625000000000 : ℝ)],
      ![(-28211503919933296541 / 2988281250000000 : ℝ),
        (31505840067894327281 / 812812500000000000 : ℝ),
          (655419274141996766766499 / 4064062500000000000 : ℝ),
            (967562292377094167 / 7968750000000 : ℝ)],
      ![(1171909860615883 / 63750000000000 : ℝ), (-79454557934504261 / 10625000000000 : ℝ),
        (967562292377094167 / 7968750000000 : ℝ), (480305536359270499 / 2500000000000 : ℝ)]]

private def quanserLY : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)],
      ![(-31878203 / 195330000 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)],
      ![(-121526873 / 39066000 : ℝ), (7327412762753905 / 3254914785990791 : ℝ), (1 : ℝ), (0 : ℝ)],
      ![(2103 / 3064 : ℝ), (-4831108047078750 / 464987826570113 : ℝ),
        (95906681621436700901250 / 125060320132376288054849 : ℝ), (1 : ℝ)]]

private def quanserDY : Fin 4 → ℝ :=
  ![(3064 : ℝ), (3254914785990791 / 12452287500000 : ℝ),
    (125060320132376288054849 / 6102965223732733125 : ℝ),
      (1680975615283110679204621151 / 6253016006618814402742450 : ℝ)]

private theorem posDef_quanserY_aux : quanserY.PosDef := by
  refine posDef_of_ldlt (L := quanserLY) (d := quanserDY) ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num [quanserLY]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [quanserLY]
  · intro i; fin_cases i <;> norm_num [quanserDY]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [quanserLY, quanserDY, quanserY]

private def quanserLZ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![(1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)],
      ![(-4550538750 / 19673389903 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)],
      ![(-300939105100 / 59020169709 : ℝ),
        (-10549500800884099 / 2365762647182629 : ℝ), (1 : ℝ), (0 : ℝ)],
      ![(196031250 / 19673389903 : ℝ), (-36759396733169275 / 2365762647182629 : ℝ),
        (23470518106867605161624343 / 27564952025970570822014828 : ℝ), (1 : ℝ)]]

private def quanserDZ : Fin 4 → ℝ :=
  ![(19673389903 / 212500000 : ℝ), (2365762647182629 / 98366949515000 : ℝ),
    (6891238006492642705503707 / 1330741489040228812500 : ℝ),
    (312294827686159936238558593383291 / 6891238006492642705503707000000 : ℝ)]

private theorem posDef_quanserZ_aux : quanserZ.PosDef := by
  refine posDef_of_ldlt (L := quanserLZ) (d := quanserDZ) ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num [quanserLZ]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [quanserLZ]
  · intro i; fin_cases i <;> norm_num [quanserDZ]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [quanserLZ, quanserDZ, quanserZ]

private def quanserLSStab : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![(1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)],
      ![(-322116907790434125056835287534824843792 /
          1287203991590210010544963846812725112065 : ℝ),
        (1 : ℝ), (0 : ℝ), (0 : ℝ)],
      ![(-6718505235759684481225767466492903333658 /
          1287203991590210010544963846812725112065 : ℝ),
        (-39496653879030523377913371806695173902779929769312 /
          9801849884293869740420842348641048458809007208637 : ℝ),
        (1 : ℝ), (0 : ℝ)],
      ![(220837090396187511522396893188524459552 /
          1287203991590210010544963846812725112065 : ℝ),
        (-148232863758806129156280789360982304484482582984622 /
          9801849884293869740420842348641048458809007208637 : ℝ),
        (244141974930291434466377689166086922857665441319955429930547150 /
          288069050194339965416093288404640390103855529425142382934295609 : ℝ),
        (1 : ℝ)]]

private def quanserDSStab : Fin 4 → ℝ :=
  ![(257440798318042002108992769362545022413 /
      1714595127588772892788713574020000000 : ℝ),
    (68612949190057088182945896440487339211663050460459 /
      1641185089277517763444828904686224517882875000000 : ℝ),
    (288069050194339965416093288404640390103855529425142382934295609 /
      36756937066102011526578158807403931720533777032388750000000 : ℝ),
    (2191617857779032712083141530988643018322347172765578643423851639166164983 /
      28806905019433996541609328840464039010385552942514238293429560900000000 : ℝ)]

private theorem posDef_quanserSStab_aux : quanserSStab.PosDef := by
  refine posDef_of_ldlt (L := quanserLSStab) (d := quanserDSStab) ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num [quanserLSStab]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [quanserLSStab]
  · intro i; fin_cases i <;> norm_num [quanserDSStab]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [quanserLSStab, quanserDSStab, quanserSStab]

private def quanserLMCoup : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![(1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)],
      ![(-870232476078424074375 / 3762322637293927737533 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)],
      ![(-19183822665554641647880 / 3762322637293927737533 : ℝ),
        (-32796095321318014076378072642569480514461135 /
          7354655110202008056666600800622005724152353 : ℝ),
        (1 : ℝ), (0 : ℝ)],
      ![(37354626807131270625 / 3762322637293927737533 : ℝ),
        (-114277118928327759796990400974021117497753750 /
          7354655110202008056666600800622005724152353 : ℝ),
        (4560301946897229634317811269164880027395137182806023913482854375 /
          5355846735027991146772896162067793517644047172094844833833212199 : ℝ),
        (1 : ℝ)]]

private def quanserDMCoup : Fin 4 → ℝ :=
  ![(3762322637293927737533 / 2032031250000000000 : ℝ),
    (7354655110202008056666600800622005724152353 /
      15290314343127353195817707812500000000000 : ℝ),
    (5355846735027991146772896162067793517644047172094844833833212199 /
      51712418743607869148437036879373477747946232031250000000000 : ℝ),
    (12135717949219399054955658090800210024120211916617637876759937836516995936564801 /
      13389616837569977866932240405169483794110117930237112084583030497500000000000 : ℝ)]

private theorem posDef_quanserMCoup_aux : quanserMCoup.PosDef := by
  refine posDef_of_ldlt (L := quanserLMCoup) (d := quanserDMCoup) ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num [quanserLMCoup]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [quanserLMCoup]
  · intro i; fin_cases i <;> norm_num [quanserDMCoup]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [quanserLMCoup, quanserDMCoup, quanserMCoup]

private def quanserLW : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![(1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)],
      ![(-87018233979402100751370348750 / 376214749397158619587894720319 : ℝ),
        (1 : ℝ), (0 : ℝ), (0 : ℝ)],
      ![(-1918313061375194647275645381600 / 376214749397158619587894720319 : ℝ),
        (-1311784407708558873481101083868519552353788340904715629 /
          294170596955572288257380997180090016146330561481580150 : ℝ),
        (1 : ℝ), (0 : ℝ)],
      ![(218075907291356020530476250 / 22130279376303448211052630607 : ℝ),
        (-4570850937184718329741594370624176131282317641544408949 /
          294170596955572288257380997180090016146330561481580150 : ℝ),
        (145921843767344630126468722281262405407357263492090994736699293973974103505721 /
          171377904050729763235837813802180551373934896380234854253777726180512297422978 : ℝ),
        (1 : ℝ)]]

private def quanserDW : Fin 4 → ℝ :=
  ![(22130279376303448211052630607 / 23906250000000000000000000 : ℝ),
    (5883411939111445765147619943601800322926611229631603 /
      24463364079550239238702854188742975000000000000000 : ℝ),
    (85688952025364881617918906901090275686967448190117427126888863090256148711489 /
      1654709607875094121447768109138006340823109408333888343750000000000000000 : ℝ),
    (((48540244678274060117647130120936046987234398184205 : ℝ) * 10 ^ 50 +
        1049806784409074291783288095710927381565277611281) /
      ((10711119003170610202239863362636284460870931023764 : ℝ) * 10 ^ 48 +
        678390861107886282018588936125000000000000000000) : ℝ)]

private theorem posDef_quanserW_aux : quanserW.PosDef := by
  refine posDef_of_ldlt (L := quanserLW) (d := quanserDW) ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num [quanserLW]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [quanserLW]
  · intro i; fin_cases i <;> norm_num [quanserDW]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [quanserLW, quanserDW, quanserW]


/-- Definitional unfolding of `quanserY`. -/
theorem quanserY_def :
    quanserY = Matrix.of ![![(3064 : ℝ), (-31878203 / 63750 : ℝ), (-121526873 / 12750 : ℝ),
      (2103 : ℝ)],
        ![(-31878203 / 63750 : ℝ), (343 : ℝ), (2144 : ℝ), (-3059 : ℝ)],
        ![(-121526873 / 12750 : ℝ), (2144 : ℝ), (96500914 / 1875 : ℝ), (3059 : ℝ)],
        ![(2103 : ℝ), (-3059 : ℝ), (3059 : ℝ), (2098999 / 50 : ℝ)]] := by rfl

/-- Definitional unfolding of `quanserF`. -/
theorem quanserF_def :
    quanserF = Matrix.of ![![(2358719 / 8500 : ℝ), (-518 : ℝ), (-28521987 / 2500 : ℝ),
      (-3061 : ℝ)]] := by rfl

/-- Definitional unfolding of `quanserZ`. -/
theorem quanserZ_def :
    quanserZ = Matrix.of ![![(19673389903 / 212500000 : ℝ), (-214143 / 10000 : ℝ),
      (-177023003 / 375000 : ℝ), (369 / 400 : ℝ)],
        ![(-214143 / 10000 : ℝ), (72509 / 2500 : ℝ), (9717 / 5000 : ℝ), (-37391 / 100 : ℝ)],
        ![(-177023003 / 375000 : ℝ), (9717 / 5000 : ℝ), (3023900647 / 375000 : ℝ),
          (1517748013 / 250000 : ℝ)],
        ![(369 / 400 : ℝ), (-37391 / 100 : ℝ), (1517748013 / 250000 : ℝ),
          (48031 / 5 : ℝ)]] := by rfl

/-- Definitional unfolding of `quanserSig`. -/
theorem quanserSig_def (α : ℝ) : quanserSig α = (1 / (2 * α)) • quanserZ := by rfl

/-- Definitional unfolding of `quanserM`. -/
theorem quanserM_def :
    quanserM = (1000000000 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by rfl

/-- Positive definiteness of `quanserY`. -/
theorem posDef_quanserY : quanserY.PosDef := posDef_quanserY_aux

/-- Positive definiteness of `quanserZ`. -/
theorem posDef_quanserZ : quanserZ.PosDef := posDef_quanserZ_aux

/-- Positive definiteness of `quanserW`. -/
theorem posDef_quanserW : quanserW.PosDef := posDef_quanserW_aux

/-- Positive definiteness of `quanserSig α` for every positive step size $\alpha > 0$. -/
theorem posDef_quanserSig {α : ℝ} (hα : 0 < α) : (quanserSig α).PosDef :=
  posDef_quanserZ.smul (by positivity)

private theorem quanser_abky {α : ℝ} (hα : α ≠ 0) :
    quanserA * quanserY + quanserB * quanserF = quanserY - (2 * α) • quanserSig α := by
  have hZ : quanserA * quanserY + quanserB * quanserF = quanserY - quanserZ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four,
        Fin.sum_univ_one, quanserA_def, quanserB_def, quanserY_def, quanserF_def, quanserZ_def,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] <;>
      norm_num
  have h2α : (2 * α) • quanserSig α = quanserZ := by
    rw [quanserSig, smul_smul]
    have hmul : (2 * α) * (1 / (2 * α)) = 1 := mul_one_div_cancel (mul_ne_zero two_ne_zero hα)
    rw [hmul, one_smul]
  rw [hZ, h2α]

/-- Feasibility of `(quanserY, quanserF, quanserSig α, quanserM)` for the Quanser QUBE-Servo 2
LMI system (17a)–(17d) at $\lambda = 0.99$ for every step size $0 < \alpha \le 1 / 40$. -/
theorem isNaturalGdLmiSolution_quanser {α : ℝ} (hα : 0 < α) (hα_le : α ≤ 1 / 40) :
    IsNaturalGdLmiSolution quanserA quanserB quanserW α quanserLambda
      quanserY quanserF (quanserSig α) quanserM := by
  have habky : quanserA * quanserY + quanserB * quanserF = quanserY - (2 * α) • quanserSig α :=
    quanser_abky hα.ne'
  have h2α : (2 * α) • quanserSig α = quanserZ := by
    rw [quanserSig, smul_smul]
    have hmul : (2 * α) * (1 / (2 * α)) = 1 := mul_one_div_cancel (mul_ne_zero two_ne_zero hα.ne')
    rw [hmul, one_smul]
  have hYinv : quanserY⁻¹ = quanserYInv := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four, quanserY_def,
        quanserYInv, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] <;>
      norm_num
  have hMpos : quanserM.PosDef := by
    rw [quanserM]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hMinv : quanserM⁻¹ = ((1 / 1000000000 : ℝ)) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [quanserM, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  rw [isNaturalGdLmiSolution_iff]
  refine ⟨habky, ?_, ?_, ?_⟩
  · rw [posSemidef_stabilityLMIBlock_iff posDef_quanserY, h2α, hYinv]
    have hEq :
        quanserLambda • quanserY - (quanserY - quanserZ)ᵀ * quanserYInv * (quanserY - quanserZ) =
          quanserSStab := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
          smul_eq_mul, Fin.sum_univ_four, quanserLambda_def, quanserY_def, quanserZ_def,
          quanserYInv, quanserSStab, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] <;>
        norm_num
    rw [hEq]
    exact posDef_quanserSStab_aux.posSemidef
  · rw [posSemidef_covarianceLMIBlock_iff hMpos, h2α, hMinv]
    have hW_eq :
        quanserW =
          (10 : ℝ) • quanserZ -
            ((1 / 1000000000 : ℝ)) • ((quanserY - quanserZ) * (quanserY - quanserZ)ᵀ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
          smul_eq_mul, Fin.sum_univ_four, quanserW, quanserZ_def, quanserY_def, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.tail_cons] <;>
        norm_num
    have hsub_eq :
        quanserSig α - quanserW -
            (quanserY - quanserZ) *
              (((1 / 1000000000 : ℝ)) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *
              (quanserY - quanserZ)ᵀ =
          (1 / (2 * α) - 10) • quanserZ := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hW_eq, quanserSig, sub_smul]
      abel
    rw [hsub_eq]
    have hcoeff : 0 < 1 / (2 * α) - 10 := by
      have h1 : (20 : ℝ) ≤ 1 / (2 * α) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    exact (posDef_quanserZ.smul hcoeff).posSemidef
  · let _ := hMpos.isUnit.invertible
    have hcoup_iff :
        (couplingLMIBlock quanserM quanserY (quanserSig α)).PosSemidef ↔
          (quanserSig α - quanserYᵀ * quanserM⁻¹ * quanserY).PosSemidef := by
      simpa only [couplingLMIBlock_def, conjTranspose_eq_transpose_of_trivial] using
        hMpos.fromBlocks₁₁ quanserY (quanserSig α)
    rw [hcoup_iff, hMinv]
    have hMCoup_eq :
        quanserMCoup =
          (20 : ℝ) • quanserZ - ((1 / 1000000000 : ℝ)) • (quanserYᵀ * quanserY) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
          smul_eq_mul, Fin.sum_univ_four, quanserMCoup, quanserZ_def, quanserY_def,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] <;>
        norm_num
    have hdecomp :
        quanserSig α -
            quanserYᵀ * (((1 / 1000000000 : ℝ)) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) * quanserY =
          (1 / (2 * α) - 20) • quanserZ + quanserMCoup := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hMCoup_eq, quanserSig, sub_smul]
      abel
    rw [hdecomp]
    have hcoeff : 0 ≤ 1 / (2 * α) - 20 := by
      have h1 : (20 : ℝ) ≤ 1 / (2 * α) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    exact (Matrix.PosDef.posSemidef_add
      (posDef_quanserZ.posSemidef.smul hcoeff) posDef_quanserMCoup_aux).posSemidef

/-- Joint verification of controllability, open-loop instability, LMI feasibility (17a)–(17d),
$\lambda$-contractivity, Schur stability, and the Theorem 2 step-size stability bound on the
4-state Quanser QUBE-Servo 2 plant across all three paper step sizes
$\alpha \in \{0.01, 0.018, 0.025\}$ at $\lambda = 0.99$ (Section 5). -/
theorem exists_quanser_naturalGdLmiSolution :
    ∀ i : Fin 3,
      let α := quanserAlphaValues i
      Matrix.IsControllable quanserA quanserB ∧
        ¬ quanserA.IsSchurStable ∧
        quanserW.PosDef ∧ quanserY.PosDef ∧ (quanserSig α).PosDef ∧ quanserM.PosDef ∧
        0 < α ∧ 0 < quanserLambda ∧ quanserLambda < 1 ∧
        IsNaturalGdLmiSolution quanserA quanserB quanserW α quanserLambda
          quanserY quanserF (quanserSig α) quanserM ∧
        IsLambdaContractive quanserLambda (lyapunovMatrix quanserY)
          (quanserA + quanserB * feedbackGain quanserF quanserY) ∧
        (quanserA + quanserB * feedbackGain quanserF quanserY).IsSchurStable ∧
        α < 1 / (spectralRadius ℂ
          ((quanserSig α * lyapunovMatrix quanserY).map Complex.ofRealHom)).toReal := by
  intro i
  dsimp only
  have hα : 0 < quanserAlphaValues i := by
    fin_cases i <;> norm_num [quanserAlphaValues_def]
  have hα_le : quanserAlphaValues i ≤ 1 / 40 := by
    fin_cases i <;> norm_num [quanserAlphaValues_def]
  have hlam0 : 0 < quanserLambda := by norm_num [quanserLambda_def]
  have hlam1 : quanserLambda < 1 := by norm_num [quanserLambda_def]
  have hsol := isNaturalGdLmiSolution_quanser hα hα_le
  have h1 := theorem1_natural_gd_control posDef_quanserW hα hlam1 hsol
  have h2 := alpha_mem_Ioo_of_isNaturalGdLmiSolution posDef_quanserW hα hlam1 hsol
  exact ⟨isControllable_quanser, not_isSchurStable_quanserA, posDef_quanserW,
    h1.1, h1.2.1, h1.2.2.1, hα, hlam0, hlam1, hsol, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h2.2⟩

end QuanserSynthesis

end

end Papers.arxiv_2503_06070
