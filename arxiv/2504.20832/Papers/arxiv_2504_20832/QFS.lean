module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Bäumer, David Sutter, Stefan Woerner,
   "Approximate Quantum Fourier Transform in Logarithmic Depth on a Line", arXiv:2504.20832,
   https://arxiv.org/abs/2504.20832. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20832.Defs
public import Papers.arxiv_2504_20832.Distances
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Quantum Fourier State Computation on a 1D Line (`lem_QFS`)

This module formalizes Section 2.2 (`lem_QFS`, `eq:AQFS`) and Appendix A (`app_pf_lem_QFS`) of
Elisa Bäumer, David Sutter, and Stefan Woerner, *"Approximate Quantum Fourier Transform in
Logarithmic Depth on a Line"* (`arXiv:2504.20832`).

We construct an explicit 1D nearest-neighbor layered unitary circuit `approxQfsCircuit n kMax` on
the meshed `2n`-qubit line `[A_{n-1}, B_0, A_{n-2}, B_1, ..., A_0, B_{n-1}]` with depth
`≤ 3 * kMax` via a symmetric systolic shift-and-`CR` sandwich schedule. We prove that its unitary
is diagonal in the computational basis, agrees with `qfsAB n` on all controlled-phase rotations
`CR_k` with `1 ≤ k ≤ kMax`, and incurs residual phase error `0 ≤ ξ ≤ n / 2^kMax` unconditionally
for every `n ≥ 1` and `kMax : ℕ`. Choosing `kMax = ⌈log₂(2π n / ε)⌉` yields **Lemma 2.1**
(`lemma_qfs`) with both full-space operator-norm bound `‖QFS - QFS^{(ε)}‖_∞ ≤ ε` (hence
`dist_{H_{ABE}} ≤ ε`, `dist_S ≤ ε`, and `dist_◇ ≤ ε`) and explicit logarithmic depth bounds.

## Main definitions

* `wirePerm`, `diagUnitary`: reusable wire-permutation and diagonal unitary helpers.
* `approxQfsCircuit`: explicit `2n`-qubit 1D nearest-neighbor circuit of depth `≤ 3 * kMax`.
* `qfsKMax`: truncation threshold `⌈log(2π n / ε) / log 2⌉`.

## Main results

* `approxQfsCircuit_depth_le`: `(approxQfsCircuit n kMax).depth ≤ 3 * kMax`.
* `opNorm_qfsAB_sub_approxQfsCircuit_le`:
  `‖(qfsAB n : Matrix _ _ ℂ) - (approxQfsCircuit n kMax).matrix‖ ≤ 2 * π * n / 2^kMax`.
* `lemma_qfs`: **Lemma 2.1 (`lem_QFS`, `eq:AQFS`)** for all `n ≥ 1` and `0 < ε < 1`, together with
  both `C * (log(n / ε) + 1)` (all `n ≥ 1`) and pure `C' * log(n / ε)` (all `n ≥ 2`) depth bounds.
* `lemma_qfs_adjoint`: matching approximate `QFS†` bound via `(approxQfsCircuit n kMax).adjoint`
  (used in Section 3, `eq:backwardqft`).
-/

public section

namespace Papers.arxiv_2504_20832

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

/-! ### Diagonal and Wire-Permutation Unitary Helpers -/

/-- Reindexing bitstrings `Fin W → Bool` by precomposing with a wire permutation `σ`:
`wirePerm σ x = x ∘ σ`. -/
@[expose] def wirePerm {W : ℕ} (σ : Equiv.Perm (Fin W)) : Equiv.Perm (Fin W → Bool) :=
  Equiv.arrowCongr σ.symm (Equiv.refl Bool)

theorem wirePerm_apply {W : ℕ} (σ : Equiv.Perm (Fin W)) (x : Fin W → Bool) (q : Fin W) :
    wirePerm σ x q = x (σ q) := by
  rfl

theorem wirePerm_refl (W : ℕ) : wirePerm (Equiv.refl (Fin W)) = Equiv.refl _ := by
  ext x q; rfl

theorem wirePerm_trans {W : ℕ} (τ σ : Equiv.Perm (Fin W)) :
    wirePerm (τ.trans σ) = (wirePerm σ).trans (wirePerm τ) := by
  ext x q; rfl

theorem permUnitary_wirePerm_mul {W : ℕ} (τ σ : Equiv.Perm (Fin W)) :
    permUnitary (wirePerm τ) * permUnitary (wirePerm σ) = permUnitary (wirePerm (τ.trans σ)) := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply]
  simp only [permUnitary_apply]
  rw [Finset.sum_eq_single (wirePerm σ x)]
  · simp only [↓reduceIte, mul_one]
    have hiff : (y = wirePerm τ (wirePerm σ x)) ↔ y = wirePerm (τ.trans σ) x := by
      rw [wirePerm_trans]
      rfl
    exact if_congr hiff rfl rfl
  · intro z _ hz
    simp [hz]
  · simp

theorem permUnitary_wirePerm_refl (W : ℕ) :
    permUnitary (wirePerm (Equiv.refl (Fin W))) = 1 := by
  apply Subtype.ext
  ext y x
  rw [permUnitary_apply, wirePerm_refl, Equiv.refl_apply, Submonoid.coe_one, Matrix.one_apply]

theorem permUnitary_wirePerm_symm {W : ℕ} (σ : Equiv.Perm (Fin W)) :
    star (permUnitary (wirePerm σ)) = permUnitary (wirePerm σ.symm) := by
  apply Subtype.ext
  ext y x
  rw [Unitary.coe_star, Matrix.star_apply, permUnitary_apply, permUnitary_apply]
  have hiff : (x = wirePerm σ y) ↔ y = wirePerm σ.symm x := by
    constructor
    · intro h
      funext q
      rw [wirePerm_apply, h, wirePerm_apply, Equiv.apply_symm_apply]
    · intro h
      funext q
      rw [wirePerm_apply, h, wirePerm_apply, Equiv.symm_apply_apply]
  by_cases h : x = wirePerm σ y
  · rw [ite_eq_left h, star_one, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, star_zero, ite_eq_right (fun h' => h (hiff.mpr h'))]

/-- A diagonal unitary matrix on `W` qubits defined by unit-modulus phases `f`. -/
noncomputable def diagUnitary {W : ℕ} (f : (Fin W → Bool) → ℂ)
    (hf : ∀ x, f x * star (f x) = 1) : unitaryGroup (Fin W → Bool) ℂ :=
  ⟨Matrix.diagonal f, by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1 with x : 1
    exact hf x⟩

theorem diagUnitary_apply {W : ℕ} (f : (Fin W → Bool) → ℂ) (hf : ∀ x, f x * star (f x) = 1)
    (y x : Fin W → Bool) :
    (diagUnitary f hf : Matrix _ _ ℂ) y x = if y = x then f x else 0 := by
  by_cases h : y = x
  · subst h; simp [diagUnitary]
  · simp [diagUnitary, h]

theorem diagUnitary_mul {W : ℕ} (f g : (Fin W → Bool) → ℂ)
    (hf : ∀ x, f x * star (f x) = 1) (hg : ∀ x, g x * star (g x) = 1) :
    diagUnitary f hf * diagUnitary g hg =
      diagUnitary (fun x => f x * g x) (fun x => by
        rw [star_mul']
        calc f x * g x * (star (f x) * star (g x))
            = (f x * star (f x)) * (g x * star (g x)) := by ring
          _ = 1 * 1 := by rw [hf x, hg x]
          _ = 1 := one_mul 1) := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul]
  change (Matrix.diagonal f * Matrix.diagonal g) y x = Matrix.diagonal (fun z => f z * g z) y x
  rw [Matrix.diagonal_mul_diagonal]

theorem conj_permUnitary_diagUnitary {W : ℕ} (σ : Equiv.Perm (Fin W))
    (f : (Fin W → Bool) → ℂ) (hf : ∀ x, f x * star (f x) = 1) :
    star (permUnitary (wirePerm σ)) * diagUnitary f hf * permUnitary (wirePerm σ) =
      diagUnitary (fun x => f (wirePerm σ x)) (fun x => hf (wirePerm σ x)) := by
  rw [mul_assoc]
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, diagUnitary_apply]
  have hrow : ∀ z : Fin W → Bool,
      (star (permUnitary (wirePerm σ))).val y z =
        if z = wirePerm σ y then 1 else 0 := by
    intro z
    rw [Unitary.coe_star, Matrix.star_apply, permUnitary_apply]
    by_cases h : z = wirePerm σ y
    · rw [ite_eq_left h, star_one]
    · rw [ite_eq_right h, star_zero]
  have hcol : ∀ z : Fin W → Bool,
      ((diagUnitary f hf).val * (permUnitary (wirePerm σ)).val) z x =
        if z = wirePerm σ x then f (wirePerm σ x) else 0 := by
    intro z
    rw [Matrix.mul_apply, Finset.sum_eq_single (wirePerm σ x)]
    · rw [diagUnitary_apply, permUnitary_apply, ite_eq_left rfl, mul_one]
    · intro w _ hw
      rw [permUnitary_apply, ite_eq_right hw, mul_zero]
    · simp
  calc ∑ z, (star (permUnitary (wirePerm σ))).val y z *
          (((diagUnitary f hf).val * (permUnitary (wirePerm σ)).val) z x)
      = ∑ z, (if z = wirePerm σ y then (1 : ℂ) else 0) *
          (if z = wirePerm σ x then f (wirePerm σ x) else 0) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [hrow z, hcol z]
    _ = if wirePerm σ y = wirePerm σ x then f (wirePerm σ x) else 0 := by
          rw [Finset.sum_eq_single (wirePerm σ y)]
          · simp
          · intro z _ hz; simp [hz]
          · simp
    _ = if y = x then f (wirePerm σ x) else 0 := by
          exact if_congr (Equiv.apply_eq_iff_eq (wirePerm σ)) rfl rfl

theorem opNorm_sub_le_of_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : unitaryGroup ι ℂ) (f g : ι → ℂ)
    (hU : ∀ y x, (U : Matrix ι ι ℂ) y x = if y = x then f x else 0)
    (hV : ∀ y x, (V : Matrix ι ι ℂ) y x = if y = x then g x else 0)
    {ε : ℝ} (hε : 0 ≤ ε) (hbd : ∀ x, ‖f x - g x‖ ≤ ε) :
    ‖(U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)‖ ≤ ε := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun ψ => ?_
  change ‖WithLp.toLp 2 (((U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)) *ᵥ ψ.ofLp)‖ ≤ ε * ‖ψ‖
  have hsq : ‖WithLp.toLp 2 (((U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)) *ᵥ ψ.ofLp)‖ ^ 2 ≤
      (ε * ‖ψ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hmul : (((U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)) *ᵥ ψ.ofLp) i =
        (f i - g i) * ψ.ofLp i := by
      rw [mulVec, dotProduct, Finset.sum_eq_single i]
      · rw [Matrix.sub_apply, hU i i, hV i i, ite_eq_left rfl, ite_eq_left rfl]
      · intro j _ hj
        rw [Matrix.sub_apply, hU i j, hV i j, ite_eq_right (Ne.symm hj),
          ite_eq_right (Ne.symm hj), sub_self, zero_mul]
      · simp
    change ‖(((U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)) *ᵥ ψ.ofLp) i‖ ^ 2 ≤ ε ^ 2 * ‖ψ.ofLp i‖ ^ 2
    rw [hmul, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hbd i) 2) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-! ### Nearest-Neighbor `CR_k` and `SWAP` Layers -/

/-- Phase factor `e^{2πi / 2^k}` when `a && b = true`, and `1` otherwise. -/
noncomputable def crPhase (k : ℕ) (a b : Bool) : ℂ :=
  if a && b then Complex.exp (Complex.I * (2 * Real.pi / (2 ^ k : ℝ))) else 1

theorem crPhase_mul_star (k : ℕ) (a b : Bool) : crPhase k a b * star (crPhase k a b) = 1 := by
  by_cases h : a && b
  · set θ : ℝ := 2 * Real.pi / (2 ^ k : ℝ)
    have hcr : crPhase k a b = Complex.exp (Complex.I * (θ : ℂ)) := by
      simp only [crPhase, h, ↓reduceIte, θ]
      push_cast; rfl
    rw [hcr, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    have h0 : Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  · simp [crPhase, h]

private theorem placed_ctrlRk_matrix {W : ℕ} (q : Fin W) (hq : q.val + 1 < W) (k : ℕ) :
    (LineGate.adj q hq (ctrlRkGate k)).toPlacedGate.matrix =
      diagUnitary (fun x => crPhase k (x q) (x ⟨q.val + 1, hq⟩))
        (fun x => crPhase_mul_star k (x q) (x ⟨q.val + 1, hq⟩)) := by
  apply Subtype.ext
  ext y x
  change (place (LineGate.adjEmb q hq) (ctrlRkGate k) : Matrix _ _ ℂ) y x = _
  rw [place_apply, diagUnitary_apply, ctrlRkGate_apply]
  simp only [Function.comp_apply, LineGate.adjEmb_zero, LineGate.adjEmb_one]
  by_cases hyx : y = x
  · subst hyx
    have hall : ∀ j : Fin W, (¬∃ i : Fin 2, LineGate.adjEmb q hq i = j) → y j = y j :=
      fun _ _ => rfl
    rw [ite_eq_left hall, ite_eq_left rfl, ite_eq_left rfl]
    rfl
  · rw [ite_eq_right hyx]
    by_cases h1 : ∀ j : Fin W, (¬∃ i : Fin 2, LineGate.adjEmb q hq i = j) → y j = x j
    · rw [ite_eq_left h1]
      have h2 : y ∘ LineGate.adjEmb q hq ≠ x ∘ LineGate.adjEmb q hq := by
        intro heq
        apply hyx
        funext j
        by_cases hj : ∃ i : Fin 2, LineGate.adjEmb q hq i = j
        · rcases hj with ⟨i, rfl⟩
          exact congrFun heq i
        · exact h1 j hj
      rw [ite_eq_right h2]
    · rw [ite_eq_right h1]

private theorem placed_swap_matrix {W : ℕ} (q : Fin W) (hq : q.val + 1 < W) :
    (LineGate.adj q hq swapGate).toPlacedGate.matrix =
      permUnitary (wirePerm (Equiv.swap q ⟨q.val + 1, hq⟩)) := by
  apply Subtype.ext
  ext y x
  change (place (LineGate.adjEmb q hq) swapGate : Matrix _ _ ℂ) y x = _
  rw [place_apply, permUnitary_apply, swapGate_apply]
  simp only [Function.comp_apply, LineGate.adjEmb_zero, LineGate.adjEmb_one]
  have hiff : ((∀ j : Fin W, (¬∃ i : Fin 2, LineGate.adjEmb q hq i = j) → y j = x j) ∧
        (y q = x ⟨q.val + 1, hq⟩ ∧ y ⟨q.val + 1, hq⟩ = x q)) ↔
      y = wirePerm (Equiv.swap q ⟨q.val + 1, hq⟩) x := by
    constructor
    · rintro ⟨hoff, h0, h1⟩
      funext j
      rw [wirePerm_apply]
      by_cases hj0 : j = q
      · subst hj0; rw [Equiv.swap_apply_left]; exact h0
      · by_cases hj1 : j = ⟨q.val + 1, hq⟩
        · subst hj1; rw [Equiv.swap_apply_right]; exact h1
        · rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1]
          apply hoff j
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hj0 (by simpa [LineGate.adjEmb_zero] using hi.symm)
          · exact hj1 (by simpa [LineGate.adjEmb_one] using hi.symm)
    · intro h
      refine ⟨fun j hj => ?_, ?_, ?_⟩
      · have hj0 : j ≠ q := fun heq => hj ⟨0, by rw [LineGate.adjEmb_zero, heq]⟩
        have hj1 : j ≠ ⟨q.val + 1, hq⟩ := fun heq => hj ⟨1, by rw [LineGate.adjEmb_one, heq]⟩
        rw [h, wirePerm_apply, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
      · rw [h, wirePerm_apply, Equiv.swap_apply_left]
      · rw [h, wirePerm_apply, Equiv.swap_apply_right]
  by_cases h : y = wirePerm (Equiv.swap q ⟨q.val + 1, hq⟩) x
  · obtain ⟨hoff, h01⟩ := hiff.mpr h
    rw [ite_eq_left hoff, ite_eq_left h01, ite_eq_left h]
  · rw [ite_eq_right h]
    by_cases hoff : ∀ j : Fin W, (¬∃ i : Fin 2, LineGate.adjEmb q hq i = j) → y j = x j
    · rw [ite_eq_left hoff]
      have hn01 : ¬(y q = x ⟨q.val + 1, hq⟩ ∧ y ⟨q.val + 1, hq⟩ = x q) :=
        fun h01 => h (hiff.mp ⟨hoff, h01⟩)
      rw [ite_eq_right hn01]
    · rw [ite_eq_right hoff]

/-- Build a depth-1 parallel layer of nearest-neighbor 2-qubit gates from strictly separated
adjacent wire pairs `(q, q + 1)`. -/
noncomputable def adjLayer {W : ℕ} (pairs : List { q : Fin W // q.val + 1 < W })
    (hsep : pairs.Pairwise fun a b => a.1.val + 1 < b.1.val) (U : Gate 2) : LineLayer W where
  gates := pairs.map fun p => LineGate.adj p.1 p.2 U
  pairwise_disjoint := by
    rw [List.pairwise_map]
    refine hsep.imp fun {a b} hab => ?_
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [LineGate.support_adj, Finset.mem_insert, Finset.mem_singleton] at hj1 hj2
    rcases hj1 with rfl | rfl <;> rcases hj2 with h | h <;>
      simp only [Fin.ext_iff] at h <;> omega

private theorem matrix_adjLayer_ctrlRk {W : ℕ} (pairs : List { q : Fin W // q.val + 1 < W })
    (hsep : pairs.Pairwise fun a b => a.1.val + 1 < b.1.val) (k : ℕ) :
    (adjLayer pairs hsep (ctrlRkGate k)).matrix =
      diagUnitary
        (fun x => (pairs.map fun p => crPhase k (x p.1) (x ⟨p.1.val + 1, p.2⟩)).prod)
        (fun x => by
          induction pairs with
          | nil => simp
          | cons p ps ih =>
            simp only [List.map_cons, List.prod_cons, star_mul']
            calc crPhase k (x p.1) (x ⟨p.1.val + 1, p.2⟩) *
                  (ps.map fun r => crPhase k (x r.1) (x ⟨r.1.val + 1, r.2⟩)).prod *
                  (star (crPhase k (x p.1) (x ⟨p.1.val + 1, p.2⟩)) *
                    star (ps.map fun r => crPhase k (x r.1) (x ⟨r.1.val + 1, r.2⟩)).prod)
                = (crPhase k (x p.1) (x ⟨p.1.val + 1, p.2⟩) *
                    star (crPhase k (x p.1) (x ⟨p.1.val + 1, p.2⟩))) *
                    ((ps.map fun r => crPhase k (x r.1) (x ⟨r.1.val + 1, r.2⟩)).prod *
                      star (ps.map fun r => crPhase k (x r.1) (x ⟨r.1.val + 1, r.2⟩)).prod) := by
                    ring
              _ = 1 * 1 := by rw [crPhase_mul_star, ih (List.pairwise_cons.mp hsep).2]
              _ = 1 := one_mul 1) := by
  induction pairs with
  | nil =>
    apply Subtype.ext
    ext y x
    have hnil : (adjLayer ([] : List { q : Fin W // q.val + 1 < W }) hsep (ctrlRkGate k)).matrix =
        1 := LineLayer.matrix_mk_nil _
    rw [hnil, Submonoid.coe_one, Matrix.one_apply, diagUnitary_apply]
    simp
  | cons p ps ih =>
    have hps : ps.Pairwise fun a b => a.1.val + 1 < b.1.val := (List.pairwise_cons.mp hsep).2
    have hstep : (adjLayer (p :: ps) hsep (ctrlRkGate k)).matrix =
        (adjLayer ps hps (ctrlRkGate k)).matrix *
          (LineGate.adj p.1 p.2 (ctrlRkGate k)).toPlacedGate.matrix :=
      LineLayer.matrix_mk_cons _ _ _
    rw [hstep, ih hps, placed_ctrlRk_matrix, diagUnitary_mul]
    apply Subtype.ext
    ext y x
    rw [diagUnitary_apply, diagUnitary_apply]
    simp only [List.map_cons, List.prod_cons, mul_comm]

private theorem matrix_adjLayer_swap {W : ℕ} (pairs : List { q : Fin W // q.val + 1 < W })
    (hsep : pairs.Pairwise fun a b => a.1.val + 1 < b.1.val) :
    (adjLayer pairs hsep swapGate).matrix =
      permUnitary (wirePerm
        (pairs.foldr (fun p acc => acc.trans (Equiv.swap p.1 ⟨p.1.val + 1, p.2⟩))
          (Equiv.refl (Fin W)))) := by
  induction pairs with
  | nil =>
    simp only [List.foldr_nil]
    rw [permUnitary_wirePerm_refl]
    exact LineLayer.matrix_mk_nil _
  | cons p ps ih =>
    have hps : ps.Pairwise fun a b => a.1.val + 1 < b.1.val := (List.pairwise_cons.mp hsep).2
    have hstep : (adjLayer (p :: ps) hsep swapGate).matrix =
        (adjLayer ps hps swapGate).matrix *
          (LineGate.adj p.1 p.2 swapGate).toPlacedGate.matrix :=
      LineLayer.matrix_mk_cons _ _ _
    rw [hstep, ih hps, placed_swap_matrix, permUnitary_wirePerm_mul]
    rfl

/-! ### Systolic Permutation Invariant and 1D QFS Sandwich Circuit -/

private def qfsPermFwd (n d : ℕ) (hd : d ≤ n) (q : Fin (2 * n)) : Fin (2 * n) :=
  if h1 : q.val < d then ⟨2 * q.val, by omega⟩
  else if h2 : q.val < 2 * n - d then
    if (q.val - d) % 2 = 0 then ⟨q.val + d, by omega⟩
    else ⟨q.val - d, by omega⟩
  else ⟨2 * (q.val - n) + 1, by have := q.isLt; omega⟩

private def qfsPermInv (n d : ℕ) (hd : d ≤ n) (p : Fin (2 * n)) : Fin (2 * n) :=
  if h1 : p.val % 2 = 0 then
    if h2 : p.val / 2 < d then ⟨p.val / 2, by have := p.isLt; omega⟩
    else ⟨p.val - d, by have := p.isLt; omega⟩
  else
    if h2 : p.val / 2 < n - d then ⟨p.val + d, by have := p.isLt; omega⟩
    else ⟨n + p.val / 2, by have := p.isLt; omega⟩

/-- The wire permutation at step `d ≤ n` of the systolic 1D QFS schedule:
- positions `0 .. d - 1` hold `A_{n-1}, ..., A_{n-d}` (`2*q`);
- positions `d .. 2*n - d - 1` hold interleaved `(A_{n-1-d-m}, B_m)` (`q + d` / `q - d`);
- positions `2*n - d .. 2*n - 1` hold `B_{n-d}, ..., B_{n-1}` (`2*(q - n) + 1`). -/
def qfsPerm (n d : ℕ) (hd : d ≤ n) : Equiv.Perm (Fin (2 * n)) where
  toFun := qfsPermFwd n d hd
  invFun := qfsPermInv n d hd
  left_inv q := by
    have hq := q.isLt
    by_cases h1 : q.val < d
    · have hf : qfsPermFwd n d hd q = ⟨2 * q.val, by omega⟩ := by
        unfold qfsPermFwd; exact dite_eq_left h1
      rw [hf]
      apply Fin.ext
      unfold qfsPermInv
      have hev : (2 * q.val) % 2 = 0 := by omega
      have hdiv : (2 * q.val) / 2 < d := by omega
      rw [dite_eq_left hev, dite_eq_left hdiv]
      dsimp only; omega
    · by_cases h2 : q.val < 2 * n - d
      · by_cases hpar : (q.val - d) % 2 = 0
        · have hf : qfsPermFwd n d hd q = ⟨q.val + d, by omega⟩ := by
            unfold qfsPermFwd
            rw [dite_eq_right h1, dite_eq_left h2, ite_eq_left hpar]
          rw [hf]
          apply Fin.ext
          unfold qfsPermInv
          have hev : (q.val + d) % 2 = 0 := by omega
          have hdiv : ¬((q.val + d) / 2 < d) := by omega
          rw [dite_eq_left hev, dite_eq_right hdiv]
          dsimp only; omega
        · have hf : qfsPermFwd n d hd q = ⟨q.val - d, by omega⟩ := by
            unfold qfsPermFwd
            rw [dite_eq_right h1, dite_eq_left h2, ite_eq_right hpar]
          rw [hf]
          apply Fin.ext
          unfold qfsPermInv
          have hodd : ¬((q.val - d) % 2 = 0) := by omega
          have hdiv : (q.val - d) / 2 < n - d := by omega
          rw [dite_eq_right hodd, dite_eq_left hdiv]
          dsimp only; omega
      · have hf : qfsPermFwd n d hd q = ⟨2 * (q.val - n) + 1, by omega⟩ := by
          unfold qfsPermFwd
          rw [dite_eq_right h1, dite_eq_right h2]
        rw [hf]
        apply Fin.ext
        unfold qfsPermInv
        have hodd : ¬((2 * (q.val - n) + 1) % 2 = 0) := by omega
        have hdiv : ¬((2 * (q.val - n) + 1) / 2 < n - d) := by omega
        rw [dite_eq_right hodd, dite_eq_right hdiv]
        dsimp only; omega
  right_inv p := by
    have hp := p.isLt
    by_cases hev : p.val % 2 = 0
    · by_cases hlt : p.val / 2 < d
      · have hi : qfsPermInv n d hd p = ⟨p.val / 2, by omega⟩ := by
          unfold qfsPermInv
          rw [dite_eq_left hev, dite_eq_left hlt]
        rw [hi]
        apply Fin.ext
        unfold qfsPermFwd
        rw [dite_eq_left hlt]
        dsimp only; omega
      · have hi : qfsPermInv n d hd p = ⟨p.val - d, by omega⟩ := by
          unfold qfsPermInv
          rw [dite_eq_left hev, dite_eq_right hlt]
        rw [hi]
        apply Fin.ext
        unfold qfsPermFwd
        have h1 : ¬(p.val - d < d) := by omega
        have h2 : p.val - d < 2 * n - d := by omega
        have hpar : (p.val - d - d) % 2 = 0 := by omega
        rw [dite_eq_right h1, dite_eq_left h2, ite_eq_left hpar]
        dsimp only; omega
    · by_cases hlt : p.val / 2 < n - d
      · have hi : qfsPermInv n d hd p = ⟨p.val + d, by omega⟩ := by
          unfold qfsPermInv
          rw [dite_eq_right hev, dite_eq_left hlt]
        rw [hi]
        apply Fin.ext
        unfold qfsPermFwd
        have h1 : ¬(p.val + d < d) := by omega
        have h2 : p.val + d < 2 * n - d := by omega
        have hpar : ¬((p.val + d - d) % 2 = 0) := by omega
        rw [dite_eq_right h1, dite_eq_left h2, ite_eq_right hpar]
        dsimp only; omega
      · have hi : qfsPermInv n d hd p = ⟨n + p.val / 2, by omega⟩ := by
          unfold qfsPermInv
          rw [dite_eq_right hev, dite_eq_right hlt]
        rw [hi]
        apply Fin.ext
        unfold qfsPermFwd
        have h1 : ¬(n + p.val / 2 < d) := by omega
        have h2 : ¬(n + p.val / 2 < 2 * n - d) := by omega
        rw [dite_eq_right h1, dite_eq_right h2]
        dsimp only; omega

private theorem qfsPerm_zero (n : ℕ) : qfsPerm n 0 (Nat.zero_le n) = Equiv.refl (Fin (2 * n)) := by
  ext q
  simp only [qfsPerm, qfsPermFwd, Equiv.coe_fn_mk, Equiv.refl_apply, Nat.not_lt_zero, ↓reduceDIte,
    Nat.sub_zero, q.isLt]
  split_ifs <;> simp

private def swapStepFn (n d : ℕ) (q : Fin (2 * n)) : Fin (2 * n) :=
  if h1 : d + 1 ≤ q.val ∧ q.val + 1 < 2 * n - d ∧ (q.val - d) % 2 = 1 then
    ⟨q.val + 1, by omega⟩
  else if h2 : d + 2 ≤ q.val ∧ q.val < 2 * n - d ∧ (q.val - d) % 2 = 0 then
    ⟨q.val - 1, by omega⟩
  else q

private theorem swapStepFn_involutive (n d : ℕ) : Function.Involutive (swapStepFn n d) := by
  intro q
  by_cases h1 : d + 1 ≤ q.val ∧ q.val + 1 < 2 * n - d ∧ (q.val - d) % 2 = 1
  · have hf : swapStepFn n d q = ⟨q.val + 1, by omega⟩ := by
      unfold swapStepFn; exact dite_eq_left h1
    rw [hf]
    apply Fin.ext
    unfold swapStepFn
    have ha : ¬(d + 1 ≤ q.val + 1 ∧ q.val + 1 + 1 < 2 * n - d ∧ (q.val + 1 - d) % 2 = 1) := by
      omega
    have hb : d + 2 ≤ q.val + 1 ∧ q.val + 1 < 2 * n - d ∧ (q.val + 1 - d) % 2 = 0 := by omega
    rw [dite_eq_right ha, dite_eq_left hb]
    dsimp only; omega
  · by_cases h2 : d + 2 ≤ q.val ∧ q.val < 2 * n - d ∧ (q.val - d) % 2 = 0
    · have hf : swapStepFn n d q = ⟨q.val - 1, by omega⟩ := by
        unfold swapStepFn; rw [dite_eq_right h1, dite_eq_left h2]
      rw [hf]
      apply Fin.ext
      unfold swapStepFn
      have ha : d + 1 ≤ q.val - 1 ∧ q.val - 1 + 1 < 2 * n - d ∧ (q.val - 1 - d) % 2 = 1 := by
        omega
      rw [dite_eq_left ha]
      dsimp only; omega
    · have hf : swapStepFn n d q = q := by
        unfold swapStepFn; rw [dite_eq_right h1, dite_eq_right h2]
      rw [hf, hf]

/-- The involutive wire permutation performed by `swapStepLayer n d`. -/
def swapStepPerm (n d : ℕ) : Equiv.Perm (Fin (2 * n)) :=
  (swapStepFn_involutive n d).toPerm (swapStepFn n d)

private theorem swapStepPerm_symm (n d : ℕ) : (swapStepPerm n d).symm = swapStepPerm n d := by
  ext q; rfl

private theorem swapStepPerm_trans_qfsPerm (n d : ℕ) (hd : d + 1 ≤ n) :
    (swapStepPerm n d).trans (qfsPerm n d (by omega)) = qfsPerm n (d + 1) hd := by
  ext q
  change (qfsPermFwd n d (by omega) (swapStepFn n d q) : ℕ) = (qfsPermFwd n (d + 1) hd q : ℕ)
  by_cases hlt : q.val < d
  · have h1 : ¬(d + 1 ≤ q.val ∧ q.val + 1 < 2 * n - d ∧ (q.val - d) % 2 = 1) := by omega
    have h2 : ¬(d + 2 ≤ q.val ∧ q.val < 2 * n - d ∧ (q.val - d) % 2 = 0) := by omega
    have hs : swapStepFn n d q = q := by unfold swapStepFn; rw [dite_eq_right h1, dite_eq_right h2]
    have hlt1 : q.val < d + 1 := by omega
    rw [hs]
    unfold qfsPermFwd
    rw [dite_eq_left hlt, dite_eq_left hlt1]
  · by_cases heq : q.val = d
    · have h1 : ¬(d + 1 ≤ q.val ∧ q.val + 1 < 2 * n - d ∧ (q.val - d) % 2 = 1) := by omega
      have h2 : ¬(d + 2 ≤ q.val ∧ q.val < 2 * n - d ∧ (q.val - d) % 2 = 0) := by omega
      have hs : swapStepFn n d q = q := by
        unfold swapStepFn; rw [dite_eq_right h1, dite_eq_right h2]
      have hlt2 : q.val < 2 * n - d := by omega
      have hlt1 : q.val < d + 1 := by omega
      have hpar : (q.val - d) % 2 = 0 := by omega
      rw [hs]
      unfold qfsPermFwd
      rw [dite_eq_right hlt, dite_eq_left hlt2, ite_eq_left hpar, dite_eq_left hlt1]
      dsimp only; omega
    · by_cases hmid : q.val + 1 < 2 * n - d
      · by_cases hpar : (q.val - d) % 2 = 1
        · have h1 : d + 1 ≤ q.val ∧ q.val + 1 < 2 * n - d ∧ (q.val - d) % 2 = 1 := by omega
          have hs : swapStepFn n d q = ⟨q.val + 1, by omega⟩ := by
            unfold swapStepFn; exact dite_eq_left h1
          have hna : ¬(q.val + 1 < d) := by omega
          have hnb : q.val + 1 < 2 * n - d := by omega
          have hnc : (q.val + 1 - d) % 2 = 0 := by omega
          have hra : ¬(q.val < d + 1) := by omega
          have hrb : q.val < 2 * n - (d + 1) := by omega
          have hrc : (q.val - (d + 1)) % 2 = 0 := by omega
          rw [hs]
          unfold qfsPermFwd
          rw [dite_eq_right hna, dite_eq_left hnb, ite_eq_left hnc, dite_eq_right hra,
            dite_eq_left hrb, ite_eq_left hrc]
          dsimp only; omega
        · have h1 : ¬(d + 1 ≤ q.val ∧ q.val + 1 < 2 * n - d ∧ (q.val - d) % 2 = 1) := by omega
          have h2 : d + 2 ≤ q.val ∧ q.val < 2 * n - d ∧ (q.val - d) % 2 = 0 := by omega
          have hs : swapStepFn n d q = ⟨q.val - 1, by omega⟩ := by
            unfold swapStepFn; rw [dite_eq_right h1, dite_eq_left h2]
          have hna : ¬(q.val - 1 < d) := by omega
          have hnb : q.val - 1 < 2 * n - d := by omega
          have hnc : ¬((q.val - 1 - d) % 2 = 0) := by omega
          have hra : ¬(q.val < d + 1) := by omega
          have hrb : q.val < 2 * n - (d + 1) := by omega
          have hrc : ¬((q.val - (d + 1)) % 2 = 0) := by omega
          rw [hs]
          unfold qfsPermFwd
          rw [dite_eq_right hna, dite_eq_left hnb, ite_eq_right hnc, dite_eq_right hra,
            dite_eq_left hrb, ite_eq_right hrc]
          dsimp only; omega
      · by_cases hend : q.val = 2 * n - d - 1
        · have h1 : ¬(d + 1 ≤ q.val ∧ q.val + 1 < 2 * n - d ∧ (q.val - d) % 2 = 1) := by omega
          have h2 : ¬(d + 2 ≤ q.val ∧ q.val < 2 * n - d ∧ (q.val - d) % 2 = 0) := by omega
          have hs : swapStepFn n d q = q := by
            unfold swapStepFn; rw [dite_eq_right h1, dite_eq_right h2]
          have hnb : q.val < 2 * n - d := by omega
          have hnc : ¬((q.val - d) % 2 = 0) := by omega
          have hra : ¬(q.val < d + 1) := by omega
          have hrb : ¬(q.val < 2 * n - (d + 1)) := by omega
          rw [hs]
          unfold qfsPermFwd
          rw [dite_eq_right hlt, dite_eq_left hnb, ite_eq_right hnc, dite_eq_right hra,
            dite_eq_right hrb]
          dsimp only; omega
        · have h1 : ¬(d + 1 ≤ q.val ∧ q.val + 1 < 2 * n - d ∧ (q.val - d) % 2 = 1) := by omega
          have h2 : ¬(d + 2 ≤ q.val ∧ q.val < 2 * n - d ∧ (q.val - d) % 2 = 0) := by omega
          have hs : swapStepFn n d q = q := by
            unfold swapStepFn; rw [dite_eq_right h1, dite_eq_right h2]
          have hnb : ¬(q.val < 2 * n - d) := by omega
          have hra : ¬(q.val < d + 1) := by omega
          have hrb : ¬(q.val < 2 * n - (d + 1)) := by omega
          rw [hs]
          unfold qfsPermFwd
          rw [dite_eq_right hlt, dite_eq_right hnb, dite_eq_right hra, dite_eq_right hrb]

/-- Strictly separated list of adjacent pairs `(d + 2*m, d + 2*m + 1)` for `0 ≤ m < n - d`. -/
def crStepPairs (n d : ℕ) : List { q : Fin (2 * n) // q.val + 1 < 2 * n } :=
  (List.range (n - d)).attach.map fun ⟨m, hm⟩ =>
    ⟨⟨d + 2 * m, by rw [List.mem_range] at hm; omega⟩,
      by dsimp only; rw [List.mem_range] at hm; omega⟩

private theorem crStepPairs_sep (n d : ℕ) :
    (crStepPairs n d).Pairwise fun a b => a.1.val + 1 < b.1.val := by
  unfold crStepPairs
  rw [List.pairwise_map]
  have hr : (List.range (n - d)).Pairwise (· < ·) := List.pairwise_lt_range
  have ha : (List.range (n - d)).attach.Pairwise fun a b => a.1 < b.1 := by
    rw [← List.pairwise_map]
    simpa [List.attach_map_val] using hr
  exact ha.imp fun {a b} hab => by dsimp only; omega

/-- Depth-1 parallel `CR_{d+1}` layer at step `d` of the systolic 1D QFS circuit. -/
noncomputable def crStepLayer (n d : ℕ) : LineLayer (2 * n) :=
  adjLayer (crStepPairs n d) (crStepPairs_sep n d) (ctrlRkGate (d + 1))

/-- Strictly separated list of adjacent pairs `(d + 2*m + 1, d + 2*m + 2)` for
`0 ≤ m < n - d - 1`. -/
def swapStepPairs (n d : ℕ) : List { q : Fin (2 * n) // q.val + 1 < 2 * n } :=
  (List.range (n - d - 1)).attach.map fun ⟨m, hm⟩ =>
    ⟨⟨d + 2 * m + 1, by rw [List.mem_range] at hm; omega⟩,
      by dsimp only; rw [List.mem_range] at hm; omega⟩

private theorem swapStepPairs_sep (n d : ℕ) :
    (swapStepPairs n d).Pairwise fun a b => a.1.val + 1 < b.1.val := by
  unfold swapStepPairs
  rw [List.pairwise_map]
  have hr : (List.range (n - d - 1)).Pairwise (· < ·) := List.pairwise_lt_range
  have ha : (List.range (n - d - 1)).attach.Pairwise fun a b => a.1 < b.1 := by
    rw [← List.pairwise_map]
    simpa [List.attach_map_val] using hr
  exact ha.imp fun {a b} hab => by dsimp only; omega

/-- Depth-1 parallel SWAP layer shifting registers `A` and `B` past each other at step `d`. -/
noncomputable def swapStepLayer (n d : ℕ) : LineLayer (2 * n) :=
  adjLayer (swapStepPairs n d) (swapStepPairs_sep n d) swapGate

private theorem foldr_swap_apply {W : ℕ} (pairs : List { q : Fin W // q.val + 1 < W })
    (hsep : pairs.Pairwise fun a b => a.1.val + 1 < b.1.val) (q : Fin W) :
    (pairs.foldr (fun p acc => acc.trans (Equiv.swap p.1 ⟨p.1.val + 1, p.2⟩))
      (Equiv.refl (Fin W)) q : ℕ) =
      if ∃ p ∈ pairs, p.1 = q then q.val + 1
      else if ∃ p ∈ pairs, p.1.val + 1 = q.val then q.val - 1
      else q.val := by
  induction pairs with
  | nil => simp
  | cons p ps ih =>
    have hcons := List.pairwise_cons.mp hsep
    have hps := hcons.2
    have hgt : ∀ r ∈ ps, p.1.val + 1 < r.1.val := hcons.1
    simp only [List.foldr_cons, Equiv.trans_apply]
    set acc := ps.foldr (fun r acc => acc.trans (Equiv.swap r.1 ⟨r.1.val + 1, r.2⟩))
      (Equiv.refl (Fin W))
    have hacc := ih hps
    by_cases hq0 : q = p.1
    · subst hq0
      have hn1 : ¬∃ r ∈ ps, r.1 = p.1 := fun ⟨r, hr, heq⟩ => by
        have := hgt r hr; rw [heq] at this; omega
      have hn2 : ¬∃ r ∈ ps, r.1.val + 1 = p.1.val := fun ⟨r, hr, heq⟩ => by
        have := hgt r hr; omega
      have hfix : acc p.1 = p.1 := Fin.ext (by rw [hacc, ite_eq_right hn1, ite_eq_right hn2])
      rw [hfix, Equiv.swap_apply_left]
      have hex : ∃ r ∈ p :: ps, r.1 = p.1 := ⟨p, List.mem_cons_self, rfl⟩
      rw [ite_eq_left hex]
    · by_cases hq1 : q = ⟨p.1.val + 1, p.2⟩
      · subst hq1
        have hn1 : ¬∃ r ∈ ps, r.1 = ⟨p.1.val + 1, p.2⟩ := fun ⟨r, hr, heq⟩ => by
          have := hgt r hr; have hv := congrArg Fin.val heq; dsimp only at hv; omega
        have hn2 : ¬∃ r ∈ ps, r.1.val + 1 = p.1.val + 1 := fun ⟨r, hr, heq⟩ => by
          have := hgt r hr; omega
        have hfix : acc ⟨p.1.val + 1, p.2⟩ = ⟨p.1.val + 1, p.2⟩ :=
          Fin.ext (by rw [hacc, ite_eq_right hn1, ite_eq_right hn2])
        rw [hfix, Equiv.swap_apply_right]
        have hn : ¬∃ r ∈ p :: ps, r.1 = ⟨p.1.val + 1, p.2⟩ := by
          rintro ⟨r, hmem, heq⟩
          rw [List.mem_cons] at hmem
          rcases hmem with rfl | hr
          · have hv := congrArg Fin.val heq; dsimp only at hv; omega
          · exact hn1 ⟨r, hr, heq⟩
        have hex : ∃ r ∈ p :: ps, r.1.val + 1 = p.1.val + 1 := ⟨p, List.mem_cons_self, rfl⟩
        rw [ite_eq_right hn, ite_eq_left hex]
        dsimp only; omega
      · have hne0 : acc q ≠ p.1 := by
          intro heq
          have hval := congrArg Fin.val heq
          rw [hacc] at hval
          split_ifs at hval with e1 e2
          · obtain ⟨r, hr, rfl⟩ := e1; have := hgt r hr; omega
          · obtain ⟨r, hr, hre⟩ := e2; have := hgt r hr; omega
          · exact hq0 (Fin.ext hval)
        have hne1 : acc q ≠ ⟨p.1.val + 1, p.2⟩ := by
          intro heq
          have hval := congrArg Fin.val heq
          dsimp only at hval
          rw [hacc] at hval
          split_ifs at hval with e1 e2
          · obtain ⟨r, hr, rfl⟩ := e1; have := hgt r hr; omega
          · obtain ⟨r, hr, hre⟩ := e2; have := hgt r hr; omega
          · exact hq1 (Fin.ext hval)
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1, hacc]
        have hiff1 : (∃ r ∈ p :: ps, r.1 = q) ↔ (∃ r ∈ ps, r.1 = q) := by
          constructor
          · rintro ⟨r, hmem, hreq⟩
            rw [List.mem_cons] at hmem
            rcases hmem with rfl | hr
            · exact absurd hreq.symm hq0
            · exact ⟨r, hr, hreq⟩
          · rintro ⟨r, hr, hreq⟩; exact ⟨r, List.mem_cons_of_mem _ hr, hreq⟩
        have hiff2 : (∃ r ∈ p :: ps, r.1.val + 1 = q.val) ↔
            (∃ r ∈ ps, r.1.val + 1 = q.val) := by
          constructor
          · rintro ⟨r, hmem, hreq⟩
            rw [List.mem_cons] at hmem
            rcases hmem with rfl | hr
            · exact absurd (Fin.ext hreq.symm) hq1
            · exact ⟨r, hr, hreq⟩
          · rintro ⟨r, hr, hreq⟩; exact ⟨r, List.mem_cons_of_mem _ hr, hreq⟩
        rw [if_congr hiff1.symm rfl (if_congr hiff2.symm rfl rfl)]

private theorem swapStepLayer_matrix (n d : ℕ) :
    (swapStepLayer n d).matrix = permUnitary (wirePerm (swapStepPerm n d)) := by
  rw [swapStepLayer, matrix_adjLayer_swap]
  congr 2
  ext q
  rw [foldr_swap_apply _ (swapStepPairs_sep n d)]
  have h1 : (∃ p ∈ swapStepPairs n d, p.1 = q) ↔
      (d + 1 ≤ q.val ∧ q.val + 1 < 2 * n - d ∧ (q.val - d) % 2 = 1) := by
    unfold swapStepPairs
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [List.mem_map] at hp
      obtain ⟨⟨m, hm⟩, _, rfl⟩ := hp
      rw [List.mem_range] at hm
      dsimp only; omega
    · rintro ⟨h1, h2, h3⟩
      let m : ℕ := (q.val - d - 1) / 2
      have hm' : m < n - d - 1 := by omega
      have hm : m ∈ List.range (n - d - 1) := List.mem_range.mpr hm'
      refine ⟨⟨⟨d + 2 * m + 1, by omega⟩, by dsimp only; omega⟩, ?_,
        Fin.ext (by dsimp only; omega)⟩
      rw [List.mem_map]
      exact ⟨⟨m, hm⟩, List.mem_attach _ _, rfl⟩
  have h2 : (∃ p ∈ swapStepPairs n d, p.1.val + 1 = q.val) ↔
      (d + 2 ≤ q.val ∧ q.val < 2 * n - d ∧ (q.val - d) % 2 = 0) := by
    unfold swapStepPairs
    constructor
    · rintro ⟨p, hp, hv⟩
      rw [List.mem_map] at hp
      obtain ⟨⟨m, hm⟩, _, rfl⟩ := hp
      rw [List.mem_range] at hm
      dsimp only at hv; omega
    · rintro ⟨h1, h2, h3⟩
      let m : ℕ := (q.val - d - 2) / 2
      have hm' : m < n - d - 1 := by omega
      have hm : m ∈ List.range (n - d - 1) := List.mem_range.mpr hm'
      refine ⟨⟨⟨d + 2 * m + 1, by omega⟩, by dsimp only; omega⟩, ?_, by dsimp only; omega⟩
      rw [List.mem_map]
      exact ⟨⟨m, hm⟩, List.mem_attach _ _, rfl⟩
  simp only [swapStepPerm, Function.Involutive.coe_toPerm, swapStepFn, h1, h2]
  split_ifs <;> rfl

/-- Target phase contribution of step `t < n` on physical bitstring `x : Fin (2 * n) → Bool`. -/
noncomputable def qfsStepPhase (n t : ℕ) (x : Fin (2 * n) → Bool) : ℂ :=
  ∏ m ∈ Finset.range (n - t),
    if h : m + t < n then
      crPhase (t + 1) (x (aWire n ⟨n - 1 - (m + t), by omega⟩)) (x (bWire n ⟨m, by omega⟩))
    else 1

private theorem qfsStepPhase_mul_star (n t : ℕ) (x : Fin (2 * n) → Bool) :
    qfsStepPhase n t x * star (qfsStepPhase n t x) = 1 := by
  unfold qfsStepPhase
  rw [star_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun m _ => ?_
  split_ifs
  · exact crPhase_mul_star _ _ _
  · simp

private theorem list_range_prod_eq_finset {α : Type*} [CommMonoid α] (k : ℕ) (g : ℕ → α) :
    ((List.range k).map g).prod = ∏ m ∈ Finset.range k, g m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, ih, Finset.prod_range_succ]

private theorem conj_crStepLayer_matrix (n d : ℕ) (hd : d ≤ n) :
    star (permUnitary (wirePerm (qfsPerm n d hd))) * (crStepLayer n d).matrix *
        permUnitary (wirePerm (qfsPerm n d hd)) =
      diagUnitary (qfsStepPhase n d) (qfsStepPhase_mul_star n d) := by
  rw [crStepLayer, matrix_adjLayer_ctrlRk, conj_permUnitary_diagUnitary]
  apply Subtype.ext
  ext y x
  rw [diagUnitary_apply, diagUnitary_apply]
  split_ifs with hyx
  · subst hyx
    unfold crStepPairs qfsStepPhase
    rw [List.map_map, ← list_range_prod_eq_finset]
    congr 1
    let f : ℕ → ℂ := fun m =>
      if h : m + d < n then
        crPhase (d + 1) (y (aWire n ⟨n - 1 - (m + d), by omega⟩)) (y (bWire n ⟨m, by omega⟩))
      else 1
    have hmap : ((List.range (n - d)).attach.map
          ((fun p : { q : Fin (2 * n) // q.val + 1 < 2 * n } =>
              crPhase (d + 1) (wirePerm (qfsPerm n d hd) y p.1)
                (wirePerm (qfsPerm n d hd) y ⟨p.1.val + 1, p.2⟩)) ∘
            fun ⟨m, hm⟩ =>
              ⟨⟨d + 2 * m, by rw [List.mem_range] at hm; omega⟩,
                by dsimp only; rw [List.mem_range] at hm; omega⟩)) =
        (List.range (n - d)).attach.map (fun ⟨m, _⟩ => f m) := by
      refine List.map_congr_left fun ⟨m, hm⟩ _ => ?_
      have hmlt : m < n - d := List.mem_range.mp hm
      have hmt : m + d < n := by omega
      simp only [Function.comp_apply, wirePerm_apply, f, hmt, ↓reduceDIte]
      have hq1 : qfsPerm n d hd ⟨d + 2 * m, by omega⟩ =
          aWire n ⟨n - 1 - (m + d), by omega⟩ := by
        apply Fin.ext
        simp only [qfsPerm, qfsPermFwd, Equiv.coe_fn_mk, aWire_val]
        have h1 : ¬(d + 2 * m < d) := by omega
        have h2 : d + 2 * m < 2 * n - d := by omega
        have hpar : (d + 2 * m - d) % 2 = 0 := by omega
        rw [dite_eq_right h1, dite_eq_left h2, ite_eq_left hpar]
        dsimp only; omega
      have hq2 : qfsPerm n d hd ⟨d + 2 * m + 1, by omega⟩ = bWire n ⟨m, by omega⟩ := by
        apply Fin.ext
        simp only [qfsPerm, qfsPermFwd, Equiv.coe_fn_mk, bWire_val]
        have h1 : ¬(d + 2 * m + 1 < d) := by omega
        have h2 : d + 2 * m + 1 < 2 * n - d := by omega
        have hpar : ¬((d + 2 * m + 1 - d) % 2 = 0) := by omega
        rw [dite_eq_right h1, dite_eq_left h2, ite_eq_right hpar]
        dsimp only; omega
      change crPhase (d + 1) (y (qfsPerm n d hd ⟨d + 2 * m, by omega⟩))
          (y (qfsPerm n d hd ⟨d + 2 * m + 1, by omega⟩)) = _
      rw [hq1, hq2]
    rw [hmap]
    have hattach : ∀ (l : List ℕ), l.attach.map (fun ⟨m, _⟩ => f m) = l.map f := by
      intro l
      have h1 : l.attach.map (fun ⟨m, _⟩ => f m) = l.attach.map (fun i => f i.val) :=
        List.map_congr_left fun ⟨_, _⟩ _ => rfl
      rw [h1]
      exact List.attach_map_val
    exact hattach (List.range (n - d))
  · rfl

/-- Recursive systolic sandwich circuit for `rem` consecutive `CR` steps starting from step `d`. -/
noncomputable def qfsSandwich (n : ℕ) : (d rem : ℕ) → LineCircuit (2 * n)
  | _, 0 => []
  | d, 1 => [crStepLayer n d]
  | d, rem + 2 =>
      [crStepLayer n d, swapStepLayer n d] ++
        qfsSandwich n (d + 1) (rem + 1) ++
        [swapStepLayer n d]

theorem qfsSandwich_depth_le (n d rem : ℕ) : (qfsSandwich n d rem).depth ≤ 3 * rem := by
  induction rem generalizing d with
  | zero => simp [qfsSandwich, LineCircuit.depth_nil]
  | succ r ih =>
    cases r with
    | zero => simp [qfsSandwich, LineCircuit.depth_cons, LineCircuit.depth_nil]
    | succ r' =>
      simp only [qfsSandwich, LineCircuit.depth_append, LineCircuit.depth_cons,
        LineCircuit.depth_nil]
      have h := ih (d + 1)
      omega

private theorem conj_qfsSandwich_matrix (n d rem : ℕ) (hrem : d + rem ≤ n) :
    star (permUnitary (wirePerm (qfsPerm n d (by omega)))) * (qfsSandwich n d rem).matrix *
        permUnitary (wirePerm (qfsPerm n d (by omega))) =
      diagUnitary
        (fun x => ∏ t ∈ Finset.Ico d (d + rem), qfsStepPhase n t x)
        (fun x => by
          rw [star_prod, ← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun t _ => qfsStepPhase_mul_star n t x) := by
  induction rem generalizing d with
  | zero =>
    simp only [qfsSandwich, LineCircuit.matrix_nil, mul_one, Nat.add_zero,
      Finset.Ico_self, Finset.prod_empty]
    apply Subtype.ext
    ext y x
    rw [Submonoid.coe_mul, Unitary.coe_star, Matrix.mem_unitaryGroup_iff'.mp (permUnitary _).2,
      Matrix.one_apply, diagUnitary_apply]
  | succ r ih =>
    cases r with
    | zero =>
      simp only [qfsSandwich, LineCircuit.matrix_cons, LineCircuit.matrix_nil, one_mul]
      rw [conj_crStepLayer_matrix n d (by omega)]
      apply Subtype.ext
      ext y x
      rw [diagUnitary_apply, diagUnitary_apply, Nat.Ico_succ_singleton, Finset.prod_singleton]
    | succ r' =>
      set P := permUnitary (wirePerm (qfsPerm n d (by omega)))
      set S := permUnitary (wirePerm (swapStepPerm n d))
      set P' := permUnitary (wirePerm (qfsPerm n (d + 1) (by omega)))
      have hSP : S * P = P' := by
        rw [permUnitary_wirePerm_mul, swapStepPerm_trans_qfsPerm n d (by omega)]
      have hSstar : star S = S := by
        rw [permUnitary_wirePerm_symm, swapStepPerm_symm]
      have hmat : (qfsSandwich n d (r' + 2)).matrix =
          S * (qfsSandwich n (d + 1) (r' + 1)).matrix * S * (crStepLayer n d).matrix := by
        simp only [qfsSandwich, LineCircuit.matrix_append, LineCircuit.matrix_cons,
          LineCircuit.matrix_nil, one_mul, swapStepLayer_matrix, S, mul_assoc]
      have hconj : star P * (qfsSandwich n d (r' + 2)).matrix * P =
          (star P' * (qfsSandwich n (d + 1) (r' + 1)).matrix * P') *
            (star P * (crStepLayer n d).matrix * P) := by
        rw [hmat]
        have hPP : P * star P = 1 := by
          apply Subtype.ext
          exact Matrix.mem_unitaryGroup_iff.mp P.2
        have hP'star : star P' = star P * S := by
          rw [← hSP, star_mul, hSstar]
        calc star P * (S * (qfsSandwich n (d + 1) (r' + 1)).matrix * S *
              (crStepLayer n d).matrix) * P
            = (star P * S) * (qfsSandwich n (d + 1) (r' + 1)).matrix * (S * P) *
                (star P * (crStepLayer n d).matrix * P) := by
                simp only [mul_assoc]
                rw [← mul_assoc P (star P), hPP, one_mul]
          _ = (star P' * (qfsSandwich n (d + 1) (r' + 1)).matrix * P') *
                (star P * (crStepLayer n d).matrix * P) := by
                rw [hP'star, hSP]
      rw [hconj, ih (d + 1) (by omega), conj_crStepLayer_matrix n d (by omega), diagUnitary_mul]
      apply Subtype.ext
      ext y x
      rw [diagUnitary_apply, diagUnitary_apply]
      split_ifs with hyx
      · subst hyx
        have hIco : Finset.Ico d (d + (r' + 2)) =
            insert d (Finset.Ico (d + 1) (d + 1 + (r' + 1))) := by
          ext t
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        rw [hIco, Finset.prod_insert (by simp [Finset.mem_Ico]), mul_comm]
      · rfl

/-- Explicit `2n`-qubit 1D nearest-neighbor circuit implementing approximate `QFS` with controlled
phase truncation threshold `kMax`. -/
noncomputable def approxQfsCircuit (n kMax : ℕ) : LineCircuit (2 * n) :=
  qfsSandwich n 0 (min kMax n)

theorem approxQfsCircuit_depth_le (n kMax : ℕ) :
    (approxQfsCircuit n kMax).depth ≤ 3 * kMax :=
  (qfsSandwich_depth_le n 0 (min kMax n)).trans (Nat.mul_le_mul_left 3 (Nat.min_le_left _ _))

theorem approxQfsCircuit_matrix_apply (n kMax : ℕ) (y x : Fin (2 * n) → Bool) :
    ((approxQfsCircuit n kMax).matrix : Matrix _ _ ℂ) y x =
      if y = x then ∏ t ∈ Finset.range (min kMax n), qfsStepPhase n t x else 0 := by
  have h := conj_qfsSandwich_matrix n 0 (min kMax n) (by simp)
  rw [qfsPerm_zero, permUnitary_wirePerm_refl, star_one, one_mul, mul_one] at h
  have h1 := congrArg (fun (U : unitaryGroup (Fin (2 * n) → Bool) ℂ) =>
    (U : Matrix _ _ ℂ) y x) h
  rw [diagUnitary_apply] at h1
  simpa [approxQfsCircuit, Nat.Ico_zero_eq_range] using h1

/-! ### Phase Error Analysis (`app_pf_lem_QFS`, L605-655) -/

private theorem qfsAB_diag_eq_prod_steps (n : ℕ) (x : Fin (2 * n) → Bool) :
    ZMod.stdAddChar
        (bitsEquivZMod n (meshedEquiv n x).1 * bitsEquivZMod n (meshedEquiv n x).2) =
      ∏ t ∈ Finset.range n, qfsStepPhase n t x := by
  set a : Fin n → Bool := (meshedEquiv n x).1
  set b : Fin n → Bool := (meshedEquiv n x).2
  have hstd : ZMod.stdAddChar (bitsEquivZMod n a * bitsEquivZMod n b) =
      Complex.exp (2 * Real.pi * Complex.I *
        ((bitsEquivZMod n a).val * (bitsEquivZMod n b).val : ℕ) / (2 ^ n : ℕ)) := by
    have hq := Cslib.Quantum.qft_apply_eq_exp (N := 2 ^ n) (bitsEquivZMod n a) (bitsEquivZMod n b)
    rw [Cslib.Quantum.qft_apply] at hq
    have hsq : (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) ≠ 0 := by
      have hpos : (0 : ℝ) < Real.sqrt (2 ^ n : ℕ) := Real.sqrt_pos.mpr (by positivity)
      exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hpos.ne')
    have hq' : (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) *
        ZMod.stdAddChar (bitsEquivZMod n a * bitsEquivZMod n b) =
        (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (bitsEquivZMod n a).val *
            (bitsEquivZMod n b).val / (2 ^ n : ℕ)) := by
      rw [hq, div_eq_inv_mul, Complex.ofReal_inv]
    have heq := mul_left_cancel₀ hsq hq'
    rw [heq]
    congr 1
    push_cast
    ring
  rw [hstd, val_bitsEquivZMod_eq_sum, val_bitsEquivZMod_eq_sum]
  have hmul : (∑ ℓ : Fin n, (a ℓ).toNat * 2 ^ (ℓ : ℕ)) *
        (∑ m : Fin n, (b m).toNat * 2 ^ (m : ℕ)) =
      ∑ p : Fin n × Fin n, ((a p.1).toNat * (b p.2).toNat) * 2 ^ ((p.1 : ℕ) + (p.2 : ℕ)) := by
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pow_add]; ring
  rw [hmul, Nat.cast_sum, Finset.mul_sum, Finset.sum_div, Complex.exp_sum]
  have hsplit : ∏ p : Fin n × Fin n,
        Complex.exp (2 * Real.pi * Complex.I *
          (((a p.1).toNat * (b p.2).toNat * 2 ^ ((p.1 : ℕ) + (p.2 : ℕ)) : ℕ) : ℂ) /
          (2 ^ n : ℕ)) =
      ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => (p.1 : ℕ) + (p.2 : ℕ) < n),
        Complex.exp (2 * Real.pi * Complex.I *
          (((a p.1).toNat * (b p.2).toNat * 2 ^ ((p.1 : ℕ) + (p.2 : ℕ)) : ℕ) : ℂ) /
          (2 ^ n : ℕ)) := by
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun p _ hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
    let k : ℕ := (a p.1).toNat * (b p.2).toNat * 2 ^ ((p.1 : ℕ) + (p.2 : ℕ) - n)
    have hpow : (2 : ℂ) ^ ((p.1 : ℕ) + (p.2 : ℕ)) = (2 : ℂ) ^ ((p.1 : ℕ) + (p.2 : ℕ) - n) *
        (2 : ℂ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hp]
    have h2ne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := by positivity
    have harg : 2 * Real.pi * Complex.I *
        (((a p.1).toNat * (b p.2).toNat * 2 ^ ((p.1 : ℕ) + (p.2 : ℕ)) : ℕ) : ℂ) /
        (2 ^ n : ℕ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [k, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [hpow]
      field_simp [h2ne]
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [hsplit]
  -- Biject `{(ℓ, m) | ℓ + m < n}` with `Σ t ∈ range n, range (n - t)` via `t = n - 1 - ℓ - m`
  have hbij : ∏ t ∈ Finset.range n, qfsStepPhase n t x =
      ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => (p.1 : ℕ) + (p.2 : ℕ) < n),
        Complex.exp (2 * Real.pi * Complex.I *
          (((a p.1).toNat * (b p.2).toNat * 2 ^ ((p.1 : ℕ) + (p.2 : ℕ)) : ℕ) : ℂ) /
          (2 ^ n : ℕ)) := by
    unfold qfsStepPhase
    rw [Finset.prod_sigma']
    refine Finset.prod_bij
      (fun (tm : Σ _ : ℕ, ℕ) htm =>
        have h1 : tm.1 < n := Finset.mem_range.mp (Finset.mem_sigma.mp htm).1
        have h2 : tm.2 < n - tm.1 := Finset.mem_range.mp (Finset.mem_sigma.mp htm).2
        (⟨n - 1 - (tm.2 + tm.1), by omega⟩, ⟨tm.2, by omega⟩))
      (fun tm htm => by
        have h1 : tm.1 < n := Finset.mem_range.mp (Finset.mem_sigma.mp htm).1
        have h2 : tm.2 < n - tm.1 := Finset.mem_range.mp (Finset.mem_sigma.mp htm).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega)
      (fun tm₁ htm₁ tm₂ htm₂ heq => by
        rcases tm₁ with ⟨t₁, m₁⟩
        rcases tm₂ with ⟨t₂, m₂⟩
        have h1₁ : t₁ < n := Finset.mem_range.mp (Finset.mem_sigma.mp htm₁).1
        have h2₁ : m₁ < n - t₁ := Finset.mem_range.mp (Finset.mem_sigma.mp htm₁).2
        have h1₂ : t₂ < n := Finset.mem_range.mp (Finset.mem_sigma.mp htm₂).1
        have h2₂ : m₂ < n - t₂ := Finset.mem_range.mp (Finset.mem_sigma.mp htm₂).2
        have hf1 := congrArg (fun p : Fin n × Fin n => (p.1 : ℕ)) heq
        have hf2 := congrArg (fun p : Fin n × Fin n => (p.2 : ℕ)) heq
        dsimp only at hf1 hf2
        simp only [Sigma.mk.inj_iff, heq_eq_eq]
        exact ⟨by omega, by omega⟩)
      (fun p hp => by
        have hlt : (p.1 : ℕ) + (p.2 : ℕ) < n := (Finset.mem_filter.mp hp).2
        refine ⟨⟨n - 1 - (p.1 : ℕ) - (p.2 : ℕ), (p.2 : ℕ)⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
          dsimp only
          exact ⟨by omega, by omega⟩
        · apply Prod.ext
          · apply Fin.ext; dsimp only; omega
          · apply Fin.ext; rfl)
      (fun tm htm => by
        have h1 : tm.1 < n := Finset.mem_range.mp (Finset.mem_sigma.mp htm).1
        have h2 : tm.2 < n - tm.1 := Finset.mem_range.mp (Finset.mem_sigma.mp htm).2
        have hmt : tm.2 + tm.1 < n := by omega
        simp only [hmt, ↓reduceDIte]
        have ha : x (aWire n ⟨n - 1 - (tm.2 + tm.1), by omega⟩) =
            a ⟨n - 1 - (tm.2 + tm.1), by omega⟩ := rfl
        have hb : x (bWire n ⟨tm.2, by omega⟩) = b ⟨tm.2, by omega⟩ := rfl
        rw [ha, hb, crPhase]
        cases a ⟨n - 1 - (tm.2 + tm.1), by omega⟩ <;> cases b ⟨tm.2, by omega⟩
        · simp
        · simp
        · simp
        · simp only [Bool.and_true, ↓reduceIte, Bool.toNat_true, one_mul]
          congr 1
          have hexp : (n - 1 - (tm.2 + tm.1)) + tm.2 + (tm.1 + 1) = n := by omega
          have hpow : (2 : ℂ) ^ n = (2 : ℂ) ^ ((n - 1 - (tm.2 + tm.1)) + tm.2) *
              (2 : ℂ) ^ (tm.1 + 1) := by
            rw [← pow_add, hexp]
          have h2a : (2 : ℂ) ^ ((n - 1 - (tm.2 + tm.1)) + tm.2) ≠ 0 := by positivity
          have h2b : (2 : ℂ) ^ (tm.1 + 1) ≠ 0 := by positivity
          simp only [Nat.cast_pow, Nat.cast_ofNat, Complex.ofReal_ofNat, Complex.ofReal_pow]
          rw [hpow]
          field_simp [h2a, h2b])
  exact hbij.symm

/-- Residual phase angle `ξ(n, kMax, x)` neglected by `approxQfsCircuit n kMax`, in units of
`2π`. -/
noncomputable def qfsResidualPhase (n kMax : ℕ) (x : Fin (2 * n) → Bool) : ℝ :=
  ∑ t ∈ Finset.Ico (min kMax n) n,
    ∑ m ∈ Finset.range (n - t),
      if h : m + t < n then
        if x (aWire n ⟨n - 1 - (m + t), by omega⟩) && x (bWire n ⟨m, by omega⟩) then
          (1 : ℝ) / (2 ^ (t + 1) : ℝ)
        else 0
      else 0

private theorem qfsResidualPhase_nonneg (n kMax : ℕ) (x : Fin (2 * n) → Bool) :
    0 ≤ qfsResidualPhase n kMax x := by
  unfold qfsResidualPhase
  refine Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun m _ => ?_
  split_ifs <;> positivity

private theorem qfsResidualPhase_le (n kMax : ℕ) (x : Fin (2 * n) → Bool) :
    qfsResidualPhase n kMax x ≤ (n : ℝ) / (2 ^ kMax : ℝ) := by
  unfold qfsResidualPhase
  by_cases hkn : n ≤ kMax
  · rw [Nat.min_eq_right hkn, Finset.Ico_self, Finset.sum_empty]
    positivity
  · push Not at hkn
    rw [Nat.min_eq_left hkn.le]
    have hinner : ∀ t ∈ Finset.Ico kMax n,
        ∑ m ∈ Finset.range (n - t),
          (if h : m + t < n then
            if x (aWire n ⟨n - 1 - (m + t), by omega⟩) && x (bWire n ⟨m, by omega⟩) then
              (1 : ℝ) / (2 ^ (t + 1) : ℝ)
            else 0
          else 0) ≤ (n : ℝ) * ((1 / 2 : ℝ) ^ (t + 1)) := by
      intro t _
      calc ∑ m ∈ Finset.range (n - t),
            (if h : m + t < n then
              if x (aWire n ⟨n - 1 - (m + t), by omega⟩) && x (bWire n ⟨m, by omega⟩) then
                (1 : ℝ) / (2 ^ (t + 1) : ℝ)
              else 0
            else 0)
          ≤ ∑ _m ∈ Finset.range (n - t), (1 / 2 : ℝ) ^ (t + 1) := by
            refine Finset.sum_le_sum fun m _ => ?_
            split_ifs
            · rw [_root_.one_div_pow]
            · positivity
            · positivity
        _ = ((n - t : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (t + 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (t + 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast Nat.sub_le n t
    have htele : ∑ t ∈ Finset.Ico kMax n, (1 / 2 : ℝ) ^ (t + 1) =
        (1 / 2 : ℝ) ^ kMax - (1 / 2 : ℝ) ^ n := by
      have hterm : ∀ t : ℕ, (1 / 2 : ℝ) ^ (t + 1) = (1 / 2 : ℝ) ^ t - (1 / 2 : ℝ) ^ (t + 1) := by
        intro t; rw [pow_succ]; ring
      have hneg : ∑ t ∈ Finset.Ico kMax n, (1 / 2 : ℝ) ^ (t + 1) =
          -(∑ t ∈ Finset.Ico kMax n, ((1 / 2 : ℝ) ^ (t + 1) - (1 / 2 : ℝ) ^ t)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun t _ => by rw [hterm t]; ring
      have hsum := Finset.sum_Ico_sub (f := fun t => (1 / 2 : ℝ) ^ t) hkn.le
      rw [hneg, hsum]
      ring
    calc ∑ t ∈ Finset.Ico kMax n, _
        ≤ ∑ t ∈ Finset.Ico kMax n, (n : ℝ) * (1 / 2 : ℝ) ^ (t + 1) := Finset.sum_le_sum hinner
      _ = (n : ℝ) * ∑ t ∈ Finset.Ico kMax n, (1 / 2 : ℝ) ^ (t + 1) := by rw [← Finset.mul_sum]
      _ = (n : ℝ) * ((1 / 2 : ℝ) ^ kMax - (1 / 2 : ℝ) ^ n) := by rw [htele]
      _ ≤ (n : ℝ) * (1 / 2 : ℝ) ^ kMax := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
          linarith
      _ = (n : ℝ) / (2 ^ kMax : ℝ) := by rw [_root_.one_div_pow, one_div, div_eq_mul_inv]

private theorem norm_exp_I_mul_sub_one_le (r : ℝ) :
    ‖Complex.exp (Complex.I * (r : ℂ)) - 1‖ ≤ |r| := by
  have hsq : ‖Complex.exp (Complex.I * (r : ℂ)) - 1‖ ^ 2 = (2 * |Real.sin (r / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      mul_comm Complex.I (r : ℂ), Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hcos : Real.cos r = 1 - 2 * Real.sin (r / 2) ^ 2 := by
      have h := Real.cos_two_mul' (r / 2)
      rw [mul_div_cancel₀ r two_ne_zero] at h
      have hsc := Real.sin_sq_add_cos_sq (r / 2)
      linarith
    have hsc := Real.sin_sq_add_cos_sq r
    have habs : |Real.sin (r / 2)| ^ 2 = Real.sin (r / 2) ^ 2 := sq_abs _
    nlinarith [hcos, hsc, habs]
  have heq : ‖Complex.exp (Complex.I * (r : ℂ)) - 1‖ = 2 * |Real.sin (r / 2)| := by
    have h1 := sq_eq_sq₀ (norm_nonneg _) (by positivity) |>.mp hsq
    exact h1
  rw [heq]
  calc 2 * |Real.sin (r / 2)| ≤ 2 * |r / 2| :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := r / 2)) zero_le_two
    _ = |r| := by rw [abs_div, abs_two, mul_div_cancel₀ _ two_ne_zero]

private theorem prod_tail_eq_exp_residual (n kMax : ℕ) (x : Fin (2 * n) → Bool) :
    ∏ t ∈ Finset.Ico (min kMax n) n, qfsStepPhase n t x =
      Complex.exp (Complex.I * ((2 * Real.pi * qfsResidualPhase n kMax x : ℝ) : ℂ)) := by
  unfold qfsStepPhase qfsResidualPhase
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun m _ => ?_
  split_ifs with hmt hab
  · simp only [crPhase, hab, ↓reduceIte]
    congr 1
    push_cast
    ring
  · simp [crPhase, hab]
  · simp

/-- Operator-norm approximation error of `approxQfsCircuit n kMax`:
`‖QFS - QFS^{(kMax)}‖_∞ ≤ 2π n / 2^{kMax}` unconditionally for all `n, kMax : ℕ`. -/
theorem opNorm_qfsAB_sub_approxQfsCircuit_le (n kMax : ℕ) :
    ‖(qfsAB n).val - (approxQfsCircuit n kMax).matrix.val‖ ≤
      2 * Real.pi * (n : ℝ) / (2 ^ kMax : ℝ) := by
  refine opNorm_sub_le_of_diag (qfsAB n) (approxQfsCircuit n kMax).matrix
    (fun x => ∏ t ∈ Finset.range n, qfsStepPhase n t x)
    (fun x => ∏ t ∈ Finset.range (min kMax n), qfsStepPhase n t x)
    (fun y x => by rw [qfsAB_apply, qfsAB_diag_eq_prod_steps])
    (approxQfsCircuit_matrix_apply n kMax)
    (by positivity)
    fun x => ?_
  have hprod : ∏ t ∈ Finset.range n, qfsStepPhase n t x =
      (∏ t ∈ Finset.range (min kMax n), qfsStepPhase n t x) *
        ∏ t ∈ Finset.Ico (min kMax n) n, qfsStepPhase n t x := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    exact (Finset.prod_Ico_consecutive (f := fun t => qfsStepPhase n t x)
      (Nat.zero_le _) (Nat.min_le_right kMax n)).symm
  have hunit : ‖∏ t ∈ Finset.range (min kMax n), qfsStepPhase n t x‖ = 1 := by
    rw [norm_prod]
    refine Finset.prod_eq_one fun t _ => ?_
    have hmul := qfsStepPhase_mul_star n t x
    have hnsq : (‖qfsStepPhase n t x‖ ^ 2 : ℝ) = 1 := by
      have hre := congrArg Complex.re hmul
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
        Complex.one_re] at hre
      exact hre
    exact (sq_eq_one_iff.mp hnsq).resolve_right (by linarith [norm_nonneg (qfsStepPhase n t x)])
  rw [hprod, ← mul_sub_one, norm_mul, hunit, one_mul, prod_tail_eq_exp_residual]
  have hnonneg : 0 ≤ 2 * Real.pi * qfsResidualPhase n kMax x :=
    mul_nonneg (by positivity) (qfsResidualPhase_nonneg n kMax x)
  calc ‖Complex.exp (Complex.I * ((2 * Real.pi * qfsResidualPhase n kMax x : ℝ) : ℂ)) - 1‖
      ≤ |2 * Real.pi * qfsResidualPhase n kMax x| := norm_exp_I_mul_sub_one_le _
    _ = 2 * Real.pi * qfsResidualPhase n kMax x := abs_of_nonneg hnonneg
    _ ≤ 2 * Real.pi * ((n : ℝ) / (2 ^ kMax : ℝ)) :=
        mul_le_mul_of_nonneg_left (qfsResidualPhase_le n kMax x) (by positivity)
    _ = 2 * Real.pi * (n : ℝ) / (2 ^ kMax : ℝ) := by ring

/-! ### Lemma 2.1 (`lem_QFS`, `eq:AQFS`) and Adjoint Variant -/

/-- Explicit controlled-phase truncation threshold `kMax(n, ε) = ⌈log(2π n / ε) / log 2⌉`. -/
noncomputable def qfsKMax (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (2 * Real.pi * (n : ℝ) / ε) / Real.log 2)

theorem qfsKMax_error_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    2 * Real.pi * (n : ℝ) / (2 ^ qfsKMax n ε : ℝ) ≤ ε := by
  have hnum : 0 < 2 * Real.pi * (n : ℝ) / ε := by
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hceil : Real.log (2 * Real.pi * (n : ℝ) / ε) / Real.log 2 ≤ (qfsKMax n ε : ℝ) :=
    Nat.le_ceil _
  have hmul : Real.log (2 * Real.pi * (n : ℝ) / ε) ≤ (qfsKMax n ε : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2).mp hceil
  have hexp : 2 * Real.pi * (n : ℝ) / ε ≤ (2 : ℝ) ^ qfsKMax n ε := by
    calc 2 * Real.pi * (n : ℝ) / ε
        = Real.exp (Real.log (2 * Real.pi * (n : ℝ) / ε)) := (Real.exp_log hnum).symm
      _ ≤ Real.exp ((qfsKMax n ε : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hmul
      _ = (2 : ℝ) ^ (qfsKMax n ε : ℝ) := by
          rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
      _ = (2 : ℝ) ^ qfsKMax n ε := Real.rpow_natCast 2 _
  have hpow : (0 : ℝ) < (2 : ℝ) ^ qfsKMax n ε := by positivity
  rw [div_le_iff₀ hpow]
  rw [div_le_iff₀ hε] at hexp
  linarith

theorem qfsKMax_le_log {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (qfsKMax n ε : ℝ) ≤ Real.log ((n : ℝ) / ε) / Real.log 2 + 4 := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hne_ge1 : (1 : ℝ) ≤ (n : ℝ) / ε := by rw [le_div_iff₀ hε]; linarith
  have hne_pos : (0 : ℝ) < (n : ℝ) / ε := by linarith
  have h2pi_lt : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
  have hlog2pi : Real.log (2 * Real.pi) < 3 * Real.log 2 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    calc Real.log (2 * Real.pi) < Real.log 8 := Real.log_lt_log h2pi_pos h2pi_lt
      _ = Real.log ((2 : ℝ) ^ (3 : ℕ)) := by rw [h8]
      _ = 3 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hdiv2pi : Real.log (2 * Real.pi) / Real.log 2 < 3 := by
    rwa [div_lt_iff₀ hlog2]
  have hsplit : Real.log (2 * Real.pi * (n : ℝ) / ε) =
      Real.log (2 * Real.pi) + Real.log ((n : ℝ) / ε) := by
    rw [mul_div_assoc, Real.log_mul h2pi_pos.ne' hne_pos.ne']
  have hlog_ne : 0 ≤ Real.log ((n : ℝ) / ε) := Real.log_nonneg hne_ge1
  have hlog_2pi : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hnonneg : 0 ≤ Real.log (2 * Real.pi * (n : ℝ) / ε) / Real.log 2 := by
    rw [hsplit]
    exact div_nonneg (add_nonneg hlog_2pi hlog_ne) hlog2.le
  have hlt : (qfsKMax n ε : ℝ) < Real.log (2 * Real.pi * (n : ℝ) / ε) / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one hnonneg
  rw [hsplit, add_div] at hlt
  linarith

/-- **Lemma 2.1 (`lem_QFS`, `eq:AQFS`)**: For every `n ≥ 1` and `0 < ε < 1`, the explicit
`2n`-qubit nearest-neighbor 1D circuit `approxQfsCircuit n (qfsKMax n ε)` satisfies:
1. full operator-norm approximation `‖QFS_AB - QFS_AB^{(ε)}‖_∞ ≤ ε`;
2. `dist_S(QFS_AB, QFS_AB^{(ε)}) ≤ ε` (`eq:AQFS`) and `dist_◇(QFS_AB, QFS_AB^{(ε)}) ≤ ε` for every
   finite environment `E`;
3. depth `≤ 5 * log(n / ε) + 12` for all `n ≥ 1`, and pure `≤ 23 * log(n / ε)` for all `n ≥ 2`. -/
theorem lemma_qfs {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let C := approxQfsCircuit n (qfsKMax n ε)
    ‖(qfsAB n).val - C.matrix.val‖ ≤ ε ∧
    (∀ (E : Type) [Fintype E] [DecidableEq E],
      stateDist (stateSetS n E) (qfsAB n) C.matrix ≤ ε) ∧
    (∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E],
      diamondDist (E := E) (qfsAB n) C.matrix ≤ ε) ∧
    (C.depth : ℝ) ≤ 5 * Real.log ((n : ℝ) / ε) + 12 ∧
    (2 ≤ n → (C.depth : ℝ) ≤ 23 * Real.log ((n : ℝ) / ε)) := by
  intro C
  have hop : ‖(qfsAB n).val - C.matrix.val‖ ≤ ε :=
    (opNorm_qfsAB_sub_approxQfsCircuit_le n (qfsKMax n ε)).trans (qfsKMax_error_le hn hε0)
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hne_ge1 : (1 : ℝ) ≤ (n : ℝ) / ε := by
    rw [le_div_iff₀ hε0]; linarith
  have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) / ε) := Real.log_nonneg hne_ge1
  have hdepth1 : (C.depth : ℝ) ≤ 5 * Real.log ((n : ℝ) / ε) + 12 := by
    have h1 : (C.depth : ℝ) ≤ 3 * (qfsKMax n ε : ℝ) := by
      exact_mod_cast approxQfsCircuit_depth_le n (qfsKMax n ε)
    have h2 := qfsKMax_le_log hn hε0 hε1
    have hinv : Real.log ((n : ℝ) / ε) / Real.log 2 ≤ (5 / 3 : ℝ) * Real.log ((n : ℝ) / ε) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  refine ⟨hop, ?_, ?_, hdepth1, ?_⟩
  · intro E _ _
    refine stateDist_le_of_forall hε0.le fun ψ hψ => ?_
    have hnorm1 : ‖ψ‖ = 1 := (mem_stateSetS_iff n).mp hψ |>.1
    have hneE : Nonempty E := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have h0 : ψ = 0 := by ext ⟨_, e⟩; exact (IsEmpty.false e).elim
      rw [h0, norm_zero] at hnorm1
      norm_num at hnorm1
    have hstep := opNorm_eq_stateDist_unitSphere (E := E) (qfsAB n) C.matrix
    have hle : ‖unitaryEquiv (onFirst (κ := E) (qfsAB n)) ψ -
        unitaryEquiv (onFirst (κ := E) C.matrix) ψ‖ ≤
        ‖(qfsAB n).val - C.matrix.val‖ := by
      rw [hstep]
      have hdiff : ∀ φ : EuclideanSpace ℂ ((Fin (2 * n) → Bool) × E),
          unitaryEquiv (onFirst (κ := E) (qfsAB n)) φ -
            unitaryEquiv (onFirst (κ := E) C.matrix) φ =
            WithLp.toLp 2 ((((qfsAB n).val - C.matrix.val) ⊗ₖ
              (1 : Matrix E E ℂ)) *ᵥ φ.ofLp) := by
        intro φ
        ext ⟨x, e⟩
        simp only [WithLp.ofLp_sub, Pi.sub_apply, unitaryEquiv_apply, Cslib.Quantum.coe_onFirst,
          Matrix.kronecker_one_mulVec_apply, Matrix.sub_mulVec, Pi.sub_apply]
      rw [stateDist_eq_sSup]
      refine le_csSup ?_ ⟨ψ, hnorm1, rfl⟩
      refine ⟨‖((qfsAB n).val - C.matrix.val) ⊗ₖ (1 : Matrix E E ℂ)‖, ?_⟩
      rintro r ⟨φ, hφ, rfl⟩
      rw [hdiff φ]
      exact (Matrix.l2_opNorm_mulVec _ φ).trans (by rw [hφ, mul_one])
    exact hle.trans hop
  · intro E _ _ _
    exact (diamondDist_le_opNorm (E := E) (qfsAB n) C.matrix).trans hop
  · intro hn2
    have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hne_ge2 : (2 : ℝ) ≤ (n : ℝ) / ε := by
      rw [le_div_iff₀ hε0]; nlinarith
    have hlog_ge : Real.log 2 ≤ Real.log ((n : ℝ) / ε) :=
      Real.log_le_log zero_lt_two hne_ge2
    linarith

/-- Adjoint approximate QFS (`QFS†` for Section 3, `eq:backwardqft`): taking the circuit adjoint
`(approxQfsCircuit n kMax).adjoint` achieves identical depth `≤ 3 * kMax` and identical
operator-norm error `‖QFS_AB† - (QFS_AB^{(kMax)})†‖_∞ ≤ 2π n / 2^{kMax}`. -/
theorem opNorm_star_qfsAB_sub_adjoint_le (n kMax : ℕ) :
    ‖(star (qfsAB n)).val - (approxQfsCircuit n kMax).adjoint.matrix.val‖ ≤
      2 * Real.pi * (n : ℝ) / (2 ^ kMax : ℝ) := by
  have hstar : (star (qfsAB n)).val - (approxQfsCircuit n kMax).adjoint.matrix.val =
      ((qfsAB n).val - (approxQfsCircuit n kMax).matrix.val)ᴴ := by
    rw [LineCircuit.matrix_adjoint, Unitary.coe_star, Unitary.coe_star, Matrix.conjTranspose_sub]
    rfl
  rw [hstar]
  have hnorm_adj : ∀ (A : Matrix (Fin (2 * n) → Bool) (Fin (2 * n) → Bool) ℂ), ‖Aᴴ‖ = ‖A‖ := by
    intro A
    -- `‖Aᴴ‖ ≤ ‖A‖` by duality `‖Aᴴ ψ‖² = ⟨A (Aᴴ ψ), ψ⟩ ≤ ‖A‖ ‖Aᴴ ψ‖ ‖ψ‖`
    have hle : ∀ B : Matrix (Fin (2 * n) → Bool) (Fin (2 * n) → Bool) ℂ, ‖Bᴴ‖ ≤ ‖B‖ := by
      intro B
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun ψ => ?_
      change ‖WithLp.toLp 2 (Bᴴ *ᵥ ψ.ofLp)‖ ≤ ‖B‖ * ‖ψ‖
      set w : Qubits (2 * n) := WithLp.toLp 2 (Bᴴ *ᵥ ψ.ofLp)
      by_cases hw : w = 0
      · rw [hw, norm_zero]; positivity
      · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        have hinn : inner ℂ (WithLp.toLp 2 (B *ᵥ w.ofLp)) ψ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          have hsq : ((‖w‖ ^ 2 : ℝ) : ℂ) = ∑ i, star (w.ofLp i) * (Bᴴ *ᵥ ψ.ofLp) i := by
            rw [EuclideanSpace.norm_sq_eq]
            push_cast
            refine Finset.sum_congr rfl fun i _ => ?_
            change ((‖w.ofLp i‖ : ℝ) : ℂ) ^ 2 = star (w.ofLp i) * w.ofLp i
            rw [mul_comm (star (w.ofLp i)), Complex.star_def, Complex.mul_conj,
              Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          rw [hsq]
          simp only [Pi.star_apply, mulVec, dotProduct, star_sum, star_mul', Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          change ψ.ofLp j * (star (B j i) * star (w.ofLp i)) =
            star (w.ofLp i) * (star (B j i) * ψ.ofLp j)
          ring
        have hcs : ‖w‖ ^ 2 ≤ ‖B‖ * ‖w‖ * ‖ψ‖ := by
          calc ‖w‖ ^ 2 = ‖((‖w‖ ^ 2 : ℝ) : ℂ)‖ := by
                rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            _ = ‖inner ℂ (WithLp.toLp 2 (B *ᵥ w.ofLp)) ψ‖ := by rw [← hinn]
            _ ≤ ‖WithLp.toLp 2 (B *ᵥ w.ofLp)‖ * ‖ψ‖ := norm_inner_le_norm _ _
            _ ≤ (‖B‖ * ‖w‖) * ‖ψ‖ :=
                mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mulVec B w) (norm_nonneg _)
        nlinarith
    exact le_antisymm (hle A) (by simpa [conjTranspose_conjTranspose] using hle Aᴴ)
  rw [hnorm_adj]
  exact opNorm_qfsAB_sub_approxQfsCircuit_le n kMax

end Papers.arxiv_2504_20832
