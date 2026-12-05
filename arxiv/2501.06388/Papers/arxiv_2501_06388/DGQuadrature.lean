module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hunter, Eirik Endeve, M. Paul Laiu,
   Yulong Xing, "Realizability-Preserving Discontinuous Galerkin Method for Spectral Two-Moment
   Radiation Transport in Special Relativity", arXiv:2501.06388,
   https://arxiv.org/abs/2501.06388. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06388.MomentRealizability
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

/-!
# Discontinuous Galerkin Quadrature, IMEX Schemes, and Phase-Space Operators

Formalization of Sections 3.1–3.2 of Hunter, Endeve, Laiu, and Xing (`arXiv:2501.06388`), under
standard Lean axioms: LGL/LG quadrature symmetry and exactness, IMEX PD-ARS and SSPRK3 tableaux
and Shu–Osher representations, Lax–Friedrichs spatial and energy fluxes, and phase-space elements.
-/

namespace Papers.arxiv_2501_06388

open scoped BigOperators Polynomial RealInnerProductSpace
open MeasureTheory

public section
noncomputable section

/-! ### Section 1: LGL and LG Quadrature Infrastructure -/

private lemma iterate_derivative_comp_one_sub_X (p : ℝ[X]) :
    ∀ k : ℕ, (Polynomial.derivative^[k] (p.comp (1 - Polynomial.X))) =
      ((-1 : ℝ[X]) ^ k) * (Polynomial.derivative^[k] p).comp (1 - Polynomial.X)
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_derivative_comp_one_sub_X p k,
      Function.iterate_succ_apply', Polynomial.derivative_mul]
    have hconst : Polynomial.derivative ((-1 : ℝ[X]) ^ k) = 0 := by
      rw [show ((-1 : ℝ[X]) ^ k) = Polynomial.C ((-1 : ℝ) ^ k) by simp, Polynomial.derivative_C]
    rw [hconst, zero_mul, zero_add, Polynomial.derivative_comp,
      show Polynomial.derivative (1 - Polynomial.X : ℝ[X]) = -1 by simp, pow_succ]
    ring

private lemma shiftedLegendreReal_comp_one_sub_X (m : ℕ) :
    (Quadrature.shiftedLegendreReal m).comp (1 - Polynomial.X) =
      (-1 : ℝ[X]) ^ m * Quadrature.shiftedLegendreReal m := by
  set p : ℝ[X] := Polynomial.X ^ m * (1 - Polynomial.X) ^ m
  have hp : p.comp (1 - Polynomial.X) = p := by
    simp only [p, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.sub_comp, Polynomial.one_comp, sub_sub_cancel]; ring
  have hfac := Quadrature.factorial_mul_shiftedLegendreReal_eq m
  have h1 : Polynomial.C (m.factorial : ℝ) *
      (Quadrature.shiftedLegendreReal m).comp (1 - Polynomial.X) =
      Polynomial.C (m.factorial : ℝ) *
        ((-1 : ℝ[X]) ^ m * Quadrature.shiftedLegendreReal m) := by
    calc Polynomial.C (m.factorial : ℝ) *
            (Quadrature.shiftedLegendreReal m).comp (1 - Polynomial.X)
        = (Polynomial.C (m.factorial : ℝ) * Quadrature.shiftedLegendreReal m).comp
            (1 - Polynomial.X) := by rw [Polynomial.mul_comp, Polynomial.C_comp]
      _ = (Polynomial.derivative^[m] p).comp (1 - Polynomial.X) := by rw [hfac]
      _ = (-1 : ℝ[X]) ^ m * ((-1 : ℝ[X]) ^ m *
            (Polynomial.derivative^[m] p).comp (1 - Polynomial.X)) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
      _ = (-1 : ℝ[X]) ^ m * Polynomial.derivative^[m] (p.comp (1 - Polynomial.X)) := by
          rw [iterate_derivative_comp_one_sub_X p m]
      _ = (-1 : ℝ[X]) ^ m * Polynomial.derivative^[m] p := by rw [hp]
      _ = (-1 : ℝ[X]) ^ m * (Polynomial.C (m.factorial : ℝ) *
            Quadrature.shiftedLegendreReal m) := by rw [← hfac]
      _ = Polynomial.C (m.factorial : ℝ) *
            ((-1 : ℝ[X]) ^ m * Quadrature.shiftedLegendreReal m) := by ring
  exact mul_left_cancel₀
    (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))) h1

private lemma deriv_shiftedLegendreReal_eval_one_sub (m : ℕ) (t : ℝ) :
    (Quadrature.shiftedLegendreReal m).derivative.eval (1 - t) =
      (-1 : ℝ) ^ (m + 1) * (Quadrature.shiftedLegendreReal m).derivative.eval t := by
  have h := congrArg Polynomial.derivative (shiftedLegendreReal_comp_one_sub_X m)
  rw [Polynomial.derivative_comp, Polynomial.derivative_mul,
    show Polynomial.derivative (1 - Polynomial.X : ℝ[X]) = -1 by simp,
    show Polynomial.derivative ((-1 : ℝ[X]) ^ m) = 0 by
      rw [show ((-1 : ℝ[X]) ^ m) = Polynomial.C ((-1 : ℝ) ^ m) by simp, Polynomial.derivative_C],
    zero_mul, zero_add] at h
  have hev := congrArg (fun q : ℝ[X] => q.eval t) h
  simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_pow] at hev
  rw [pow_succ]; linarith

/-- Symmetry of the Gauss–Lobatto–Legendre unit nodes under `t ↦ 1 - t`. -/
theorem gaussLobattoUnitNodes_rev {m : ℕ} (hm : 1 ≤ m) (j : Fin (m + 1)) :
    Quadrature.gaussLobattoUnitNodes m (Fin.rev j) =
      1 - Quadrature.gaussLobattoUnitNodes m j := by
  by_cases hj0 : j = 0
  · subst hj0
    rw [Fin.rev_zero, Quadrature.gaussLobattoUnitNodes_zero,
      Quadrature.gaussLobattoUnitNodes_last hm]; ring
  by_cases hjm : j = Fin.last m
  · subst hjm
    rw [Fin.rev_last, Quadrature.gaussLobattoUnitNodes_zero,
      Quadrature.gaussLobattoUnitNodes_last hm]; ring
  have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero fun h => hj0 (Fin.ext h)
  have hj_lt : j.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) (fun h => hjm (Fin.ext h))
  let idx : Fin (m - 1) → Fin (m + 1) := fun i => ⟨i.1 + 1, by have := i.2; omega⟩
  let ζ₁ : Fin (m - 1) → ℝ := fun i => Quadrature.gaussLobattoUnitNodes m (idx i)
  let ζ₂ : Fin (m - 1) → ℝ := fun i => 1 - Quadrature.gaussLobattoUnitNodes m (Fin.rev (idx i))
  have hmono := Quadrature.strictMono_gaussLobattoUnitNodes hm
  have hmem_int : ∀ k : Fin (m + 1), 0 < k.1 → k.1 < m →
      Quadrature.gaussLobattoUnitNodes m k ∈ Set.Ioo (0 : ℝ) 1 := fun k hk0 hkm => by
    have h0 := hmono (show (0 : Fin (m + 1)) < k from hk0)
    have h1 := hmono (show k < Fin.last m from hkm)
    rw [Quadrature.gaussLobattoUnitNodes_zero] at h0
    rw [Quadrature.gaussLobattoUnitNodes_last hm] at h1
    exact ⟨h0, h1⟩
  have hroot_int : ∀ k : Fin (m + 1), 0 < k.1 → k.1 < m →
      (Quadrature.shiftedLegendreReal m).derivative.eval
        (Quadrature.gaussLobattoUnitNodes m k) = 0 := fun k hk0 hkm => by
    have hmem := hmem_int k hk0 hkm
    have hl := Quadrature.eval_lobattoPoly_gaussLobattoUnitNodes hm k
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X] at hl
    rcases mul_eq_zero.mp hl with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact absurd h1 (ne_of_gt hmem.1)
      · exact absurd h2 (by linarith [hmem.2])
    · exact h3
  have hidx_int : ∀ i : Fin (m - 1), 0 < (idx i).1 ∧ (idx i).1 < m := fun i => by
    have := i.2; exact ⟨by simp [idx], by simp [idx]; omega⟩
  have hrev_int : ∀ i : Fin (m - 1), 0 < (Fin.rev (idx i)).1 ∧ (Fin.rev (idx i)).1 < m := fun i =>
    by have := i.2; simp only [idx, Fin.val_rev]; omega
  obtain ⟨_, _, huniq⟩ :=
    Quadrature.existsUnique_strictMono_roots_derivative_shiftedLegendreReal hm
  have hζ₁ : StrictMono ζ₁ ∧ (∀ i, ζ₁ i ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ i, (Quadrature.shiftedLegendreReal m).derivative.eval (ζ₁ i) = 0 :=
    ⟨fun a b hab => hmono (Fin.mk_lt_mk.mpr (by omega)),
     fun i => hmem_int (idx i) (hidx_int i).1 (hidx_int i).2,
     fun i => hroot_int (idx i) (hidx_int i).1 (hidx_int i).2⟩
  have hζ₂ : StrictMono ζ₂ ∧ (∀ i, ζ₂ i ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ i, (Quadrature.shiftedLegendreReal m).derivative.eval (ζ₂ i) = 0 :=
    ⟨fun a b hab => by
      dsimp only [ζ₂]
      have hlt : Fin.rev (idx b) < Fin.rev (idx a) := by
        simp only [Fin.lt_def, Fin.val_rev, idx]; omega
      linarith [hmono hlt],
     fun i => by
      have hr := hmem_int _ (hrev_int i).1 (hrev_int i).2
      exact ⟨by linarith [hr.2], by linarith [hr.1]⟩,
     fun i => by
      dsimp only [ζ₂]
      rw [deriv_shiftedLegendreReal_eval_one_sub, hroot_int _ (hrev_int i).1 (hrev_int i).2,
        mul_zero]⟩
  have heq : ζ₁ = ζ₂ := (huniq ζ₁ hζ₁).trans (huniq ζ₂ hζ₂).symm
  have hi := congrFun heq ⟨j.1 - 1, by omega⟩
  have hidx_eq : idx ⟨j.1 - 1, by omega⟩ = j := Fin.ext (by simp [idx]; omega)
  simp only [ζ₁, ζ₂, hidx_eq] at hi; linarith

/-- Full reflection symmetry of the Gauss–Lobatto–Legendre quadrature weights. -/
theorem gaussLobattoUnitRule_weights_rev {m : ℕ} (hm : 1 ≤ m) (j : Fin (m + 1)) :
    (Quadrature.gaussLobattoUnitRule m).weights (Fin.rev j) =
      (Quadrature.gaussLobattoUnitRule m).weights j := by
  rw [Quadrature.gaussLobattoUnitRule_weights, Quadrature.gaussLobattoUnitRule_weights]
  set ξ := Quadrature.gaussLobattoUnitNodes m
  have hbasis : ∀ t : ℝ,
      (Lagrange.basis Finset.univ ξ (Fin.rev j)).eval t =
        (Lagrange.basis Finset.univ ξ j).eval (1 - t) := fun t => by
    simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    refine Finset.prod_equiv Fin.revPerm ?_ ?_
    · intro k
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Fin.revPerm_apply]
      exact ⟨fun h hr => h (by rw [← Fin.rev_rev k, hr]),
        fun h hk => h (by rw [hk, Fin.rev_rev])⟩
    · intro k _
      simp only [Fin.revPerm_apply]
      have hk : ξ (Fin.rev k) = 1 - ξ k := gaussLobattoUnitNodes_rev hm k
      have hj : ξ (Fin.rev j) = 1 - ξ j := gaussLobattoUnitNodes_rev hm j
      rw [hk, hj]
      have h1 : 1 - t - (1 - ξ k) = -(t - ξ k) := by ring
      have h2 : ξ j - (1 - ξ k) = -(1 - ξ j - ξ k) := by ring
      rw [h1, h2, inv_neg, neg_mul_neg]
  simp_rw [hbasis]
  simpa using intervalIntegral.integral_comp_sub_left
    (fun s => (Lagrange.basis Finset.univ ξ j).eval s) (1 : ℝ) (a := (0 : ℝ)) (b := 1)

/-- Endpoint weight symmetry of Gauss–Lobatto–Legendre quadrature: `w₀ = w_m`. -/
theorem gaussLobattoUnitRule_weights_zero_eq_last {m : ℕ} (hm : 1 ≤ m) :
    (Quadrature.gaussLobattoUnitRule m).weights 0 =
      (Quadrature.gaussLobattoUnitRule m).weights (Fin.last m) := by
  have h := gaussLobattoUnitRule_weights_rev hm 0
  rw [Fin.rev_zero] at h; exact h.symm

/-- The Gauss–Lobatto–Legendre quadrature weights sum to `1`. -/
theorem gaussLobattoUnitRule_sum_weights {m : ℕ} (hm : 1 ≤ m) :
    ∑ j : Fin (m + 1), (Quadrature.gaussLobattoUnitRule m).weights j = 1 :=
  (Quadrature.isExactOfDegree_gaussLobattoUnitRule hm).sum_weights

/-- The Gauss–Legendre quadrature weights sum to `1`. -/
theorem gaussLegendreUnitRule_sum_weights (m : ℕ) :
    ∑ j : Fin (m + 1), (Quadrature.gaussLegendreUnitRule m).weights j = 1 :=
  (Quadrature.isExactOfDegree_gaussLegendreUnitRule m).sum_weights

/-- Affine `(m + 1)`-point Gauss–Lobatto–Legendre node on `[a, b]`. -/
def lglNode (m : ℕ) (a b : ℝ) (q : Fin (m + 1)) : ℝ :=
  a + (b - a) * (Quadrature.gaussLobattoUnitRule m).nodes q

lemma lglNode_def (m : ℕ) (a b : ℝ) :
    lglNode m a b = fun q => a + (b - a) * (Quadrature.gaussLobattoUnitRule m).nodes q := by rfl

@[simp] lemma lglNode_zero (m : ℕ) (a b : ℝ) : lglNode m a b 0 = a := by
  simp [lglNode, Quadrature.gaussLobattoUnitRule_nodes, Quadrature.gaussLobattoUnitNodes_zero]

lemma lglNode_last {m : ℕ} (hm : 1 ≤ m) (a b : ℝ) : lglNode m a b (Fin.last m) = b := by
  simp [lglNode, Quadrature.gaussLobattoUnitRule_nodes, Quadrature.gaussLobattoUnitNodes_last hm]

lemma lglNode_mem_Ioo_interior {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hab : a < b)
    {q : Fin (m + 1)} (hq0 : 0 < q.1) (hqm : q.1 < m) :
    lglNode m a b q ∈ Set.Ioo a b := by
  have hmono := Quadrature.strictMono_gaussLobattoUnitNodes hm
  have h0 : (0 : ℝ) < Quadrature.gaussLobattoUnitNodes m q := by
    simpa [Quadrature.gaussLobattoUnitNodes_zero] using
      hmono (show (0 : Fin (m + 1)) < q from hq0)
  have h1 : Quadrature.gaussLobattoUnitNodes m q < 1 := by
    simpa [Quadrature.gaussLobattoUnitNodes_last hm] using hmono (show q < Fin.last m from hqm)
  rw [lglNode, Quadrature.gaussLobattoUnitRule_nodes]; constructor <;> nlinarith

lemma lglNode_mem_Icc (m : ℕ) {a b : ℝ} (hab : a ≤ b) (q : Fin (m + 1)) :
    lglNode m a b q ∈ Set.Icc a b := by
  have hmem := Quadrature.gaussLobattoUnitNodes_mem_Icc m q
  rw [lglNode, Quadrature.gaussLobattoUnitRule_nodes]; constructor <;> nlinarith [hmem.1, hmem.2]

/-- Affine `(m + 1)`-point Gauss–Legendre node on `[a, b]`. -/
def lgNode (m : ℕ) (a b : ℝ) (q : Fin (m + 1)) : ℝ :=
  a + (b - a) * (Quadrature.gaussLegendreUnitRule m).nodes q

lemma lgNode_def (m : ℕ) (a b : ℝ) :
    lgNode m a b = fun q => a + (b - a) * (Quadrature.gaussLegendreUnitRule m).nodes q := by rfl

lemma lgNode_mem_Ioo (m : ℕ) {a b : ℝ} (hab : a < b) (q : Fin (m + 1)) :
    lgNode m a b q ∈ Set.Ioo a b := by
  have hmem := Quadrature.gaussLegendreUnitNodes_mem_Ioo m q
  rw [lgNode, Quadrature.gaussLegendreUnitRule_nodes]; constructor <;> nlinarith [hmem.1, hmem.2]

lemma lgNode_mem_Icc (m : ℕ) {a b : ℝ} (hab : a ≤ b) (q : Fin (m + 1)) :
    lgNode m a b q ∈ Set.Icc a b := by
  have hmem := Quadrature.gaussLegendreUnitNodes_mem_Icc m q
  rw [lgNode, Quadrature.gaussLegendreUnitRule_nodes]; constructor <;> nlinarith [hmem.1, hmem.2]

/-- Affine polynomial exactness of `(m + 1)`-point LGL quadrature for degree `≤ 2 * m - 1`. -/
theorem lgl_exact_poly {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hab : a < b) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * m - 1) :
    (1 / (b - a)) * ∫ x in a..b, p.eval x =
      ∑ q : Fin (m + 1),
        (Quadrature.gaussLobattoUnitRule m).weights q * p.eval (lglNode m a b q) := by
  have hex := (Quadrature.isExactOfDegree_gaussLobattoUnitRule hm).evalInterval_poly a (b - a) hp
  rw [Quadrature.UnitRule.evalInterval_apply, add_sub_cancel] at hex
  rw [← hex, smul_eq_mul, one_div, inv_mul_cancel_left₀ (sub_ne_zero.mpr (ne_of_gt hab))]
  exact Finset.sum_congr rfl fun q _ => by simp [lglNode]

/-- Affine polynomial exactness of `(m + 1)`-point LG quadrature for degree `≤ 2 * m + 1`. -/
theorem lg_exact_poly (m : ℕ) {a b : ℝ} (hab : a < b) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * m + 1) :
    (1 / (b - a)) * ∫ x in a..b, p.eval x =
      ∑ q : Fin (m + 1),
        (Quadrature.gaussLegendreUnitRule m).weights q * p.eval (lgNode m a b q) := by
  have hex := (Quadrature.isExactOfDegree_gaussLegendreUnitRule m).evalInterval_poly a (b - a) hp
  rw [Quadrature.UnitRule.evalInterval_apply, add_sub_cancel] at hex
  rw [← hex, smul_eq_mul, one_div, inv_mul_cancel_left₀ (sub_ne_zero.mpr (ne_of_gt hab))]
  exact Finset.sum_congr rfl fun q _ => by simp [lgNode]

/-- Componentwise polynomial moment pair of degree at most `k`. -/
def IsPolyMomentPair (k : ℕ) (U : ℝ → MomentPair) : Prop :=
  (∃ p₀ : ℝ[X], p₀.natDegree ≤ k ∧ ∀ x, (U x).1 = p₀.eval x) ∧
    (∀ μ : Fin 4, ∃ pμ : ℝ[X], pμ.natDegree ≤ k ∧ ∀ x, (U x).2 μ = pμ.eval x)

lemma isPolyMomentPair_def (k : ℕ) (U : ℝ → MomentPair) :
    IsPolyMomentPair k U =
      ((∃ p₀ : ℝ[X], p₀.natDegree ≤ k ∧ ∀ x, (U x).1 = p₀.eval x) ∧
        (∀ μ : Fin 4, ∃ pμ : ℝ[X], pμ.natDegree ≤ k ∧ ∀ x, (U x).2 μ = pμ.eval x)) := by rfl

/-- Exactness of LGL quadrature for the spatial average of a degree-`k` polynomial moment pair
when `k ≤ 2 * m - 1`. -/
theorem lgl_exact_momentPair {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ 2 * m - 1) {a b : ℝ} (hab : a < b)
    {U : ℝ → MomentPair} (hU : IsPolyMomentPair k U) :
    (1 / (b - a)) • (∫ x in a..b, (U x).1, fun μ => ∫ x in a..b, (U x).2 μ) =
      ∑ q : Fin (m + 1),
        (Quadrature.gaussLobattoUnitRule m).weights q • U (lglNode m a b q) := by
  obtain ⟨⟨p₀, hp₀, hev₀⟩, hcomp⟩ := hU
  ext
  · simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_sum]; simp_rw [hev₀]
    exact lgl_exact_poly hm hab (hp₀.trans hk)
  · rename_i μ; obtain ⟨pμ, hpμ, hevμ⟩ := hcomp μ
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Prod.snd_sum, Finset.sum_apply]
    simp_rw [hevμ]; exact lgl_exact_poly hm hab (hpμ.trans hk)

/-- Exactness of LGL quadrature for the energy-weighted average `∫ U(ε) ε² dε` of a degree-`k`
polynomial moment pair when `k + 2 ≤ 2 * m - 1`. -/
theorem lgl_exact_momentPair_energy {m k : ℕ} (hm : 1 ≤ m) (hk : k + 2 ≤ 2 * m - 1)
    {εL εH : ℝ} (hε : εL < εH) {U : ℝ → MomentPair} (hU : IsPolyMomentPair k U) :
    (1 / (εH - εL)) •
        (∫ ε in εL..εH, ε ^ 2 * (U ε).1, fun μ => ∫ ε in εL..εH, ε ^ 2 * (U ε).2 μ) =
      ∑ q : Fin (m + 1),
        ((Quadrature.gaussLobattoUnitRule m).weights q * lglNode m εL εH q ^ 2) •
          U (lglNode m εL εH q) := by
  obtain ⟨⟨p₀, hp₀, hev₀⟩, hcomp⟩ := hU
  have hdeg : ∀ p : ℝ[X], p.natDegree ≤ k → (Polynomial.X ^ 2 * p).natDegree ≤ 2 * m - 1 :=
    fun p hp => by
      have hX2 : (Polynomial.X ^ 2 : ℝ[X]).natDegree = 2 := Polynomial.natDegree_X_pow 2
      have := Polynomial.natDegree_mul_le (p := (Polynomial.X ^ 2 : ℝ[X])) (q := p)
      omega
  ext
  · simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_sum]
    simp_rw [show ∀ ε : ℝ, ε ^ 2 * (U ε).1 = (Polynomial.X ^ 2 * p₀).eval ε from
      fun ε => by simp [hev₀]]
    rw [lgl_exact_poly hm hε (hdeg p₀ hp₀)]
    exact Finset.sum_congr rfl fun q _ => by
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← hev₀]; ring
  · rename_i μ; obtain ⟨pμ, hpμ, hevμ⟩ := hcomp μ
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Prod.snd_sum, Finset.sum_apply]
    simp_rw [show ∀ ε : ℝ, ε ^ 2 * (U ε).2 μ = (Polynomial.X ^ 2 * pμ).eval ε from
      fun ε => by simp [hevμ]]
    rw [lgl_exact_poly hm hε (hdeg pμ hpμ)]
    exact Finset.sum_congr rfl fun q _ => by
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← hevμ]; ring

/-! ### Section 2: IMEX PD-ARS and SSPRK3 Tableaux and Shu–Osher Form -/

/-- The 3-stage IMEX PD-ARS Butcher tableau (Eq. 1086). -/
def imexPDARSTableau : IMEXButcherTableau 3 where
  implicit :=
    { matrix := Matrix.of fun i j => match i.1, j.1 with
        | 1, 1 => 1 | 2, 1 => (1 : ℝ) / 2 | 2, 2 => (1 : ℝ) / 2 | _, _ => 0
      weights := ![(0 : ℝ), 1 / 2, 1 / 2]
      nodes := ![(0 : ℝ), 1, 1] }
  explicit :=
    { matrix := Matrix.of fun i j => match i.1, j.1 with
        | 1, 0 => 1 | 2, 0 => (1 : ℝ) / 2 | 2, 1 => (1 : ℝ) / 2 | _, _ => 0
      weights := ![(1 : ℝ) / 2, 1 / 2, 0]
      nodes := ![(0 : ℝ), 1, 1] }

lemma imexPDARSTableau_def :
    imexPDARSTableau =
      ⟨⟨Matrix.of fun i j => match i.1, j.1 with
          | 1, 1 => 1 | 2, 1 => (1 : ℝ) / 2 | 2, 2 => (1 : ℝ) / 2 | _, _ => 0,
        ![(0 : ℝ), 1 / 2, 1 / 2], ![(0 : ℝ), 1, 1]⟩,
       ⟨Matrix.of fun i j => match i.1, j.1 with
          | 1, 0 => 1 | 2, 0 => (1 : ℝ) / 2 | 2, 1 => (1 : ℝ) / 2 | _, _ => 0,
        ![(1 : ℝ) / 2, 1 / 2, 0], ![(0 : ℝ), 1, 1]⟩⟩ := by rfl

/-- IMEX PD-ARS is diagonally implicit in the stiff part and strictly explicit in the non-stiff
part. -/
theorem imexPDARSTableau_isDIRKExplicit : imexPDARSTableau.IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  exact ⟨fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [imexPDARSTableau],
    fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [imexPDARSTableau]⟩

/-- IMEX PD-ARS is globally stiffly accurate. -/
theorem imexPDARSTableau_isStifflyAccurate : imexPDARSTableau.IsStifflyAccurate := by
  rw [IMEXButcherTableau.isStifflyAccurate_iff, ButcherTableau.isStifflyAccurate_iff,
    ButcherTableau.isStifflyAccurate_iff]
  constructor <;> intro j <;> fin_cases j <;> simp [imexPDARSTableau]

/-- IMEX PD-ARS satisfies the IMEX order-1 consistency conditions. -/
theorem imexPDARSTableau_isIMEXOrderOne : imexPDARSTableau.IsIMEXOrderOne := by
  rw [IMEXButcherTableau.isIMEXOrderOne_iff, ButcherTableau.isOrderOne_iff,
    ButcherTableau.isOrderOne_iff]
  constructor <;> simp [imexPDARSTableau, Fin.sum_univ_three] <;> norm_num

/-- IMEX PD-ARS has shared implicit and explicit abscissae. -/
theorem imexPDARSTableau_hasSharedNodes : imexPDARSTableau.HasSharedNodes := by
  rw [IMEXButcherTableau.hasSharedNodes_iff]; rfl

/-- IMEX PD-ARS is node-consistent. -/
theorem imexPDARSTableau_isNodeConsistent : imexPDARSTableau.IsNodeConsistent := by
  rw [IMEXButcherTableau.isNodeConsistent_iff, ButcherTableau.isNodeConsistent_iff,
    ButcherTableau.isNodeConsistent_iff]
  refine ⟨fun i => ?_, fun i => ?_, imexPDARSTableau_hasSharedNodes⟩ <;>
    fin_cases i <;> simp [imexPDARSTableau, Fin.sum_univ_three] <;> norm_num

/-- An `s`-stage diagonally implicit IMEX scheme in Shu–Osher form (Eq. 1038), with stages
`i = 1, ..., s` indexed by `i : Fin s` and previous stages `j = 0, ..., i - 1` by `j ≤ i`. -/
structure ShuOsherIMEX (s : ℕ) where
  /-- Convex-combination coefficients `c_{ij}` in the Shu–Osher stage equation. -/
  c : Fin s → Fin s → ℝ
  /-- Forward-Euler step-size ratios `\hat{c}_{ij}` in the Shu–Osher stage equation. -/
  cHat : Fin s → Fin s → ℝ
  /-- Diagonal implicit Runge–Kutta coefficients `a_{ii}` for the stiff collision term. -/
  aDiag : Fin s → ℝ
  c_nonneg : ∀ i j : Fin s, 0 ≤ c i j
  cHat_nonneg : ∀ i j : Fin s, 0 ≤ cHat i j
  aDiag_nonneg : ∀ i : Fin s, 0 ≤ aDiag i
  c_upper : ∀ i j : Fin s, i < j → c i j = 0
  cHat_upper : ∀ i j : Fin s, i < j → cHat i j = 0
  c_rowSum : ∀ i : Fin s, ∑ j ∈ Finset.univ.filter (· ≤ i), c i j = 1

/-- Maximum explicit Shu–Osher step-size factor `max_{i, j} cHat_{ij}` (`0` if `s = 0`). -/
def ShuOsherIMEX.maxCHat {s : ℕ} (S : ShuOsherIMEX s) : ℝ :=
  if hs : 0 < s then
    have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
    Finset.univ.sup' Finset.univ_nonempty (fun p : Fin s × Fin s => S.cHat p.1 p.2)
  else 0

/-- Shu–Osher CFL scaling constant `\hat{c} = (\max_{i,j} \hat{c}_{ij})^{-1}` (Eq. 1050). -/
def ShuOsherIMEX.cHatMin {s : ℕ} (S : ShuOsherIMEX s) : ℝ := S.maxCHat⁻¹

lemma ShuOsherIMEX.cHatMin_def {s : ℕ} (S : ShuOsherIMEX s) :
    S.cHatMin = S.maxCHat⁻¹ := by rfl

lemma ShuOsherIMEX.cHat_le_maxCHat {s : ℕ} (S : ShuOsherIMEX s) (i j : Fin s) :
    S.cHat i j ≤ S.maxCHat := by
  have hs : 0 < s := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 i
  simp only [ShuOsherIMEX.maxCHat, hs, ↓reduceDIte]
  exact Finset.le_sup' (fun p : Fin s × Fin s => S.cHat p.1 p.2) (Finset.mem_univ (i, j))

lemma ShuOsherIMEX.cHatMin_mul_cHat_le_one {s : ℕ} (S : ShuOsherIMEX s)
    (hpos : 0 < S.maxCHat) (i j : Fin s) : S.cHatMin * S.cHat i j ≤ 1 := by
  rw [ShuOsherIMEX.cHatMin_def, ← div_eq_inv_mul]
  exact (div_le_one hpos).mpr (S.cHat_le_maxCHat i j)

/-- Stage-solution predicate for an `s`-stage Shu–Osher IMEX method on `U : Fin (s + 1) → E`
with `U 0 = u₀` (Eq. 1038). -/
def ShuOsherIMEX.IsStageSolution {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : ShuOsherIMEX s) (T C : E → E) (dt : ℝ) (u₀ : E) (U : Fin (s + 1) → E) : Prop :=
  U 0 = u₀ ∧ ∀ i : Fin s,
    U i.succ =
      (∑ j ∈ Finset.univ.filter (· ≤ i),
        S.c i j • (U j.castSucc + (S.cHat i j * dt) • T (U j.castSucc))) +
      (S.aDiag i * dt) • C (U i.succ)

lemma ShuOsherIMEX.isStageSolution_def {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : ShuOsherIMEX s) (T C : E → E) (dt : ℝ) (u₀ : E) (U : Fin (s + 1) → E) :
    S.IsStageSolution T C dt u₀ U =
      (U 0 = u₀ ∧ ∀ i : Fin s,
        U i.succ =
          (∑ j ∈ Finset.univ.filter (· ≤ i),
            S.c i j • (U j.castSucc + (S.cHat i j * dt) • T (U j.castSucc))) +
          (S.aDiag i * dt) • C (U i.succ)) := by rfl

/-- Shu–Osher representation of IMEX PD-ARS (Eq. 1092). -/
def imexPDARSShuOsher : ShuOsherIMEX 2 where
  c i j := match i.1, j.1 with
    | 0, 0 => 1 | 1, 0 => (1 : ℝ) / 2 | 1, 1 => (1 : ℝ) / 2 | _, _ => 0
  cHat i j := match i.1, j.1 with | 0, 0 => 1 | 1, 1 => 1 | _, _ => 0
  aDiag i := match i.1 with | 0 => 1 | _ => (1 : ℝ) / 2
  c_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  cHat_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  aDiag_nonneg i := by fin_cases i <;> norm_num
  c_upper i j h := by fin_cases i <;> fin_cases j <;> simp_all
  cHat_upper i j h := by fin_cases i <;> fin_cases j <;> simp_all
  c_rowSum i := by
    fin_cases i
    · simp [Finset.sum_filter]
    · simp [Finset.sum_filter, Fin.sum_univ_two]; norm_num

/-- The Shu–Osher CFL constant of IMEX PD-ARS is `\hat{c} = 1`. -/
theorem imexPDARSShuOsher_cHatMin : imexPDARSShuOsher.cHatMin = 1 := by
  have hmax : imexPDARSShuOsher.maxCHat = 1 := by
    simp only [ShuOsherIMEX.maxCHat, Nat.zero_lt_two, ↓reduceDIte]
    refine le_antisymm (Finset.sup'_le _ _ fun ⟨i, j⟩ _ => by
      fin_cases i <;> fin_cases j <;> norm_num [imexPDARSShuOsher]) ?_
    exact Finset.le_sup' (f := fun p : Fin 2 × Fin 2 => imexPDARSShuOsher.cHat p.1 p.2)
      (Finset.mem_univ ((0 : Fin 2), (0 : Fin 2)))
  rw [ShuOsherIMEX.cHatMin_def, hmax, inv_one]

lemma imexPDARSShuOsher_aDiag_zero : imexPDARSShuOsher.aDiag 0 = 1 := by rfl

lemma imexPDARSShuOsher_aDiag_one : imexPDARSShuOsher.aDiag 1 = (1 : ℝ) / 2 := by rfl

/-- Algebraic equivalence between the Butcher stage equations of `imexPDARSTableau` and the
Shu–Osher stage equations of `imexPDARSShuOsher`. -/
theorem imexPDARSTableau_isDAEStageSolution_iff_shuOsher {E : Type*} [AddCommGroup E]
    [Module ℝ E] (L : E →ₗ[ℝ] E) (N : E → E) (dt : ℝ) (u₀ : E) (X : Fin 3 → E) :
    imexPDARSTableau.IsDAEStageSolution (LinearMap.id : E →ₗ[ℝ] E) L N dt u₀ X ↔
      imexPDARSShuOsher.IsStageSolution N L dt u₀ X := by
  rw [IMEXButcherTableau.isDAEStageSolution_iff, ShuOsherIMEX.isStageSolution_def,
    Fin.forall_fin_succ, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [imexPDARSTableau, imexPDARSShuOsher, Fin.sum_univ_three, Finset.sum_filter,
    Fin.sum_univ_two, LinearMap.id_apply, Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two, zero_smul, one_smul, zero_add, add_zero, smul_zero, sub_zero, zero_mul, one_mul,
    le_refl, Fin.zero_le, ↓reduceIte, Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, show ¬((1 : Fin 2) ≤ 0) by decide]
  constructor
  · rintro ⟨h0, h1, h2⟩
    rw [h0] at h1 h2
    have h1z : X 1 - dt • L (X 1) - (u₀ + dt • N u₀) = 0 := sub_eq_zero.mpr h1
    have h2z : X 2 - dt • ((1 / 2 : ℝ) • L (X 1) + (1 / 2 : ℝ) • L (X 2)) -
        (u₀ + dt • ((1 / 2 : ℝ) • N u₀ + (1 / 2 : ℝ) • N (X 1))) = 0 := sub_eq_zero.mpr h2
    refine ⟨h0, ?_, ?_⟩
    · rw [h0]; exact eq_add_of_sub_eq h1
    · rw [h0]
      calc X 2 = (X 2 - dt • ((1 / 2 : ℝ) • L (X 1) + (1 / 2 : ℝ) • L (X 2)) -
              (u₀ + dt • ((1 / 2 : ℝ) • N u₀ + (1 / 2 : ℝ) • N (X 1)))) -
            (1 / 2 : ℝ) • (X 1 - dt • L (X 1) - (u₀ + dt • N u₀)) +
            ((1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • (X 1 + dt • N (X 1)) +
              (1 / 2 * dt) • L (X 2)) := by module
        _ = (1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • (X 1 + dt • N (X 1)) +
              (1 / 2 * dt) • L (X 2) := by rw [h2z, h1z, smul_zero, sub_zero, zero_add]
  · rintro ⟨h0, h1, h2⟩
    rw [h0] at h1 h2
    have h1z : X 1 - (u₀ + dt • N u₀ + dt • L (X 1)) = 0 := sub_eq_zero.mpr h1
    have h2z : X 2 - ((1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • (X 1 + dt • N (X 1)) +
        (1 / 2 * dt) • L (X 2)) = 0 := sub_eq_zero.mpr h2
    refine ⟨h0, by rw [h0]; exact sub_eq_of_eq_add h1, ?_⟩
    rw [h0]
    calc X 2 - dt • ((1 / 2 : ℝ) • L (X 1) + (1 / 2 : ℝ) • L (X 2))
        = (X 2 - ((1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • (X 1 + dt • N (X 1)) +
            (1 / 2 * dt) • L (X 2))) +
          (1 / 2 : ℝ) • (X 1 - (u₀ + dt • N u₀ + dt • L (X 1))) +
          (u₀ + dt • ((1 / 2 : ℝ) • N u₀ + (1 / 2 : ℝ) • N (X 1))) := by module
      _ = u₀ + dt • ((1 / 2 : ℝ) • N u₀ + (1 / 2 : ℝ) • N (X 1)) := by
          rw [h2z, h1z, smul_zero, add_zero, zero_add]

/-- Shu–Osher representation of the explicit 3-stage SSPRK3 scheme (Eq. 1120). -/
def ssprk3ShuOsher : ShuOsherIMEX 3 where
  c i j := match i.1, j.1 with
    | 0, 0 => 1 | 1, 0 => (3 : ℝ) / 4 | 1, 1 => (1 : ℝ) / 4
    | 2, 0 => (1 : ℝ) / 3 | 2, 2 => (2 : ℝ) / 3 | _, _ => 0
  cHat i j := match i.1, j.1 with | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0
  aDiag _ := 0
  c_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  cHat_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  aDiag_nonneg _ := le_rfl
  c_upper i j h := by fin_cases i <;> fin_cases j <;> simp_all
  cHat_upper i j h := by fin_cases i <;> fin_cases j <;> simp_all
  c_rowSum i := by
    fin_cases i
    · simp [Finset.sum_filter]
    · simp [Finset.sum_filter, Fin.sum_univ_three]; norm_num
    · simp [Finset.sum_filter, Fin.sum_univ_three]; norm_num

/-- The Shu–Osher CFL constant of SSPRK3 is `\hat{c} = 1`. -/
theorem ssprk3ShuOsher_cHatMin : ssprk3ShuOsher.cHatMin = 1 := by
  have hmax : ssprk3ShuOsher.maxCHat = 1 := by
    simp only [ShuOsherIMEX.maxCHat, Nat.zero_lt_succ, ↓reduceDIte]
    refine le_antisymm (Finset.sup'_le _ _ fun ⟨i, j⟩ _ => by
      fin_cases i <;> fin_cases j <;> norm_num [ssprk3ShuOsher]) ?_
    exact Finset.le_sup' (f := fun p : Fin 3 × Fin 3 => ssprk3ShuOsher.cHat p.1 p.2)
      (Finset.mem_univ ((0 : Fin 3), (0 : Fin 3)))
  rw [ShuOsherIMEX.cHatMin_def, hmax, inv_one]

/-! ### Section 3: DG Numerical Fluxes, Operators, and Phase-Space Elements -/

/-- Lax–Friedrichs spatial numerical flux (Eq. 845). -/
def numFluxSpace (a : ℝ) (uL uR fL fR : MomentPair) : MomentPair :=
  (1 / 2 : ℝ) • ((fL + fR) - a • (uR - uL))

lemma numFluxSpace_def :
    numFluxSpace = fun a uL uR fL fR => (1 / 2 : ℝ) • ((fL + fR) - a • (uR - uL)) := by rfl

/-- Lax–Friedrichs energy numerical flux (Eq. 857). -/
def numFluxEnergy (aEps : ℝ) (uTildeL uTildeR fEpsL fEpsR : MomentPair) : MomentPair :=
  (1 / 2 : ℝ) • ((fEpsL + fEpsR) - aEps • (uTildeR - uTildeL))

lemma numFluxEnergy_def :
    numFluxEnergy = fun aEps uTildeL uTildeR fEpsL fEpsR =>
      (1 / 2 : ℝ) • ((fEpsL + fEpsR) - aEps • (uTildeR - uTildeL)) := by rfl

/-- One-dimensional spatial DG explicit operator `\Gamma^ℓ` (Eq. 1666) via LGL quadrature. -/
def gammaSpace (d m_x : ℕ) (cHat dt dx : ℝ) (U : Fin (m_x + 1) → MomentPair)
    (fHatLo fHatHi : MomentPair) : MomentPair :=
  (∑ q : Fin (m_x + 1), (Quadrature.gaussLobattoUnitRule m_x).weights q • U q) -
    (((d + 1 : ℝ) * cHat * dt) / dx) • (fHatHi - fHatLo)

lemma gammaSpace_def (d m_x : ℕ) :
    gammaSpace d m_x = fun cHat dt dx U fHatLo fHatHi =>
      (∑ q : Fin (m_x + 1), (Quadrature.gaussLobattoUnitRule m_x).weights q • U q) -
        (((d + 1 : ℝ) * cHat * dt) / dx) • (fHatHi - fHatLo) := by rfl

/-- Equivalence of `gammaSpace` with the integral formula Eq. (1666) for degree-`k` polynomials
when `k ≤ 2 * m_x - 1`. -/
theorem gammaSpace_eq_integral {d m_x k : ℕ} (hm : 1 ≤ m_x) (hk : k ≤ 2 * m_x - 1)
    {xL xH cHat dt : ℝ} (hx : xL < xH) {U : ℝ → MomentPair} (hU : IsPolyMomentPair k U)
    (fHatLo fHatHi : MomentPair) :
    gammaSpace d m_x cHat dt (xH - xL) (fun q => U (lglNode m_x xL xH q)) fHatLo fHatHi =
      (1 / (xH - xL)) • (∫ x in xL..xH, (U x).1, fun μ => ∫ x in xL..xH, (U x).2 μ) -
        (((d + 1 : ℝ) * cHat * dt) / (xH - xL)) • (fHatHi - fHatLo) := by
  rw [gammaSpace_def]; dsimp only; rw [lgl_exact_momentPair hm hk hx hU]

/-- One-dimensional energy DG explicit operator `\Gamma^ε` (Eq. 1657) via LGL quadrature. -/
def gammaEnergy (d m_ε : ℕ) (cHat dt εL εH : ℝ) (U : Fin (m_ε + 1) → MomentPair)
    (fHatLo fHatHi : MomentPair) : MomentPair :=
  let vol := (εH ^ 3 - εL ^ 3) / 3
  ((εH - εL) / vol) •
      (∑ q : Fin (m_ε + 1),
        ((Quadrature.gaussLobattoUnitRule m_ε).weights q * lglNode m_ε εL εH q ^ 2) • U q) -
    (((d + 1 : ℝ) * cHat * dt) / vol) • (εH ^ 3 • fHatHi - εL ^ 3 • fHatLo)

lemma gammaEnergy_def (d m_ε : ℕ) :
    gammaEnergy d m_ε = fun cHat dt εL εH U fHatLo fHatHi =>
      let vol := (εH ^ 3 - εL ^ 3) / 3
      ((εH - εL) / vol) •
          (∑ q : Fin (m_ε + 1),
            ((Quadrature.gaussLobattoUnitRule m_ε).weights q * lglNode m_ε εL εH q ^ 2) • U q) -
        (((d + 1 : ℝ) * cHat * dt) / vol) • (εH ^ 3 • fHatHi - εL ^ 3 • fHatLo) := by rfl

/-- Equivalence of `gammaEnergy` with the integral formula Eq. (1657) for degree-`k` polynomials
when `k + 2 ≤ 2 * m_ε - 1`. -/
theorem gammaEnergy_eq_integral {d m_ε k : ℕ} (hm : 1 ≤ m_ε) (hk : k + 2 ≤ 2 * m_ε - 1)
    {εL εH cHat dt : ℝ} (hε : εL < εH) {U : ℝ → MomentPair} (hU : IsPolyMomentPair k U)
    (fHatLo fHatHi : MomentPair) :
    gammaEnergy d m_ε cHat dt εL εH (fun q => U (lglNode m_ε εL εH q)) fHatLo fHatHi =
      (1 / ((εH ^ 3 - εL ^ 3) / 3)) •
          (∫ ε in εL..εH, ε ^ 2 * (U ε).1, fun μ => ∫ ε in εL..εH, ε ^ 2 * (U ε).2 μ) -
        (((d + 1 : ℝ) * cHat * dt) / ((εH ^ 3 - εL ^ 3) / 3)) •
          (εH ^ 3 • fHatHi - εL ^ 3 • fHatLo) := by
  rw [gammaEnergy_def]; dsimp only
  rw [← lgl_exact_momentPair_energy hm hk hε hU, smul_smul,
    show (εH - εL) / ((εH ^ 3 - εL ^ 3) / 3) * (1 / (εH - εL)) =
      1 / ((εH ^ 3 - εL ^ 3) / 3) by field_simp [sub_ne_zero.mpr (ne_of_gt hε)]]

/-- Rectangular phase-space DG element `K = K_ε × K_x` (Section 3.1). -/
structure DGElement (d : ℕ) where
  /-- Lower energy-interval endpoint `\varepsilon_{\mathrm{L}}`. -/
  εL : ℝ
  /-- Upper energy-interval endpoint `\varepsilon_{\mathrm{H}}`. -/
  εH : ℝ
  hεL_nonneg : 0 ≤ εL
  hε_lt : εL < εH
  /-- Lower spatial-interval endpoints `x_{\mathrm{L}}^\ell`. -/
  xL : Fin d → ℝ
  /-- Upper spatial-interval endpoints `x_{\mathrm{H}}^\ell`. -/
  xH : Fin d → ℝ
  hx_lt : ∀ ℓ : Fin d, xL ℓ < xH ℓ

/-- Energy-interval width `\Delta\varepsilon = \varepsilon_{\mathrm{H}} - \varepsilon_{\mathrm{L}}`.
-/
def DGElement.dEps {d : ℕ} (K : DGElement d) : ℝ := K.εH - K.εL

lemma DGElement.dEps_def {d : ℕ} (K : DGElement d) : K.dEps = K.εH - K.εL := by rfl

/-- Spatial-interval width `\Delta x^\ell = x_{\mathrm{H}}^\ell - x_{\mathrm{L}}^\ell`. -/
def DGElement.dx {d : ℕ} (K : DGElement d) (ℓ : Fin d) : ℝ := K.xH ℓ - K.xL ℓ

/-- Weighted energy-interval volume
`|K_\varepsilon| = (\varepsilon_{\mathrm{H}}^3 - \varepsilon_{\mathrm{L}}^3)/3`. -/
def DGElement.energyVol {d : ℕ} (K : DGElement d) : ℝ := (K.εH ^ 3 - K.εL ^ 3) / 3

/-- Spatial cell volume `|K_x| = \prod_\ell \Delta x^\ell`. -/
def DGElement.spaceVol {d : ℕ} (K : DGElement d) : ℝ := ∏ ℓ : Fin d, K.dx ℓ

/-- Phase-space element volume `|K| = |K_\varepsilon| |K_x|`. -/
def DGElement.cellVol {d : ℕ} (K : DGElement d) : ℝ := K.energyVol * K.spaceVol

/-- Phase-space face volume `|\widetilde{K}^\ell|` orthogonal to spatial coordinate `\ell`. -/
def DGElement.faceVol {d : ℕ} (K : DGElement d) (ℓ : Fin d) : ℝ :=
  K.energyVol * ∏ j ∈ Finset.univ.erase ℓ, K.dx j

lemma DGElement.dEps_pos {d : ℕ} (K : DGElement d) : 0 < K.dEps := sub_pos.mpr K.hε_lt

lemma DGElement.dx_pos {d : ℕ} (K : DGElement d) (ℓ : Fin d) : 0 < K.dx ℓ :=
  sub_pos.mpr (K.hx_lt ℓ)

lemma DGElement.energyVol_pos {d : ℕ} (K : DGElement d) : 0 < K.energyVol := by
  rw [DGElement.energyVol, show K.εH ^ 3 - K.εL ^ 3 =
    (K.εH - K.εL) * (K.εH ^ 2 + K.εH * K.εL + K.εL ^ 2) by ring]
  exact div_pos (mul_pos (sub_pos.mpr K.hε_lt) (by nlinarith [K.hεL_nonneg, K.hε_lt]))
    (by norm_num)

lemma DGElement.energyVol_eq_integral {d : ℕ} (K : DGElement d) :
    K.energyVol = ∫ ε in K.εL..K.εH, ε ^ 2 := by rw [DGElement.energyVol, integral_pow]; norm_num

lemma DGElement.spaceVol_pos {d : ℕ} (K : DGElement d) : 0 < K.spaceVol :=
  Finset.prod_pos fun ℓ _ => K.dx_pos ℓ

lemma DGElement.cellVol_pos {d : ℕ} (K : DGElement d) : 0 < K.cellVol :=
  mul_pos K.energyVol_pos K.spaceVol_pos

lemma DGElement.faceVol_pos {d : ℕ} (K : DGElement d) (ℓ : Fin d) : 0 < K.faceVol ℓ :=
  mul_pos K.energyVol_pos (Finset.prod_pos fun j _ => K.dx_pos j)

/-- Tensor-product index type for the face `\widetilde{K}^\ell` using `(m_lg + 1)`-point LG
quadrature. -/
abbrev FaceIndex (d m_lg : ℕ) (ℓ : Fin d) :=
  Fin (m_lg + 1) × ({j : Fin d // j ≠ ℓ} → Fin (m_lg + 1))

/-- Normalized spatial tensor-product LG weight `\prod_{ℓ=1}^d w_{q_ℓ}`. -/
def tensorWeightSpace (d m_lg : ℕ) (q : Fin d → Fin (m_lg + 1)) : ℝ :=
  ∏ ℓ : Fin d, (Quadrature.gaussLegendreUnitRule m_lg).weights (q ℓ)

lemma tensorWeightSpace_pos (d m_lg : ℕ) (q : Fin d → Fin (m_lg + 1)) :
    0 < tensorWeightSpace d m_lg q :=
  Finset.prod_pos fun ℓ _ => Quadrature.isPositive_gaussLegendreUnitRule m_lg (q ℓ)

/-- Normalized face tensor-product LG weight with the `\varepsilon^2` energy Jacobian. -/
def tensorWeightFace {d : ℕ} (K : DGElement d) (m_lg : ℕ) (ℓ : Fin d)
    (q : FaceIndex d m_lg ℓ) : ℝ :=
  (K.dEps / K.energyVol) *
    (Quadrature.gaussLegendreUnitRule m_lg).weights q.1 *
    (lgNode m_lg K.εL K.εH q.1) ^ 2 *
    ∏ j : {j : Fin d // j ≠ ℓ}, (Quadrature.gaussLegendreUnitRule m_lg).weights (q.2 j)

lemma tensorWeightFace_pos {d : ℕ} (K : DGElement d) (m_lg : ℕ) (ℓ : Fin d)
    (q : FaceIndex d m_lg ℓ) : 0 < tensorWeightFace K m_lg ℓ q := by
  rw [tensorWeightFace]
  have hε : 0 < lgNode m_lg K.εL K.εH q.1 :=
    lt_of_le_of_lt K.hεL_nonneg (lgNode_mem_Ioo m_lg K.hε_lt q.1).1
  exact mul_pos (mul_pos (mul_pos (div_pos K.dEps_pos K.energyVol_pos)
    (Quadrature.isPositive_gaussLegendreUnitRule m_lg q.1)) (sq_pos_of_pos hε))
    (Finset.prod_pos fun j _ => Quadrature.isPositive_gaussLegendreUnitRule m_lg (q.2 j))

/-- Explicit forward Euler cell-average update `U_K^{(ij)}` (Eq. 1674) via tensor-product LG
quadrature. -/
def uExplicitStep {d : ℕ} (K : DGElement d) (m_lg : ℕ)
    (Γε : (Fin d → Fin (m_lg + 1)) → MomentPair)
    (Γx : (ℓ : Fin d) → FaceIndex d m_lg ℓ → MomentPair) : MomentPair :=
  (1 / (d + 1 : ℝ)) •
    ((∑ qx : Fin d → Fin (m_lg + 1), tensorWeightSpace d m_lg qx • Γε qx) +
      ∑ ℓ : Fin d, ∑ q : FaceIndex d m_lg ℓ, tensorWeightFace K m_lg ℓ q • Γx ℓ q)

lemma uExplicitStep_def {d : ℕ} (K : DGElement d) (m_lg : ℕ) :
    uExplicitStep K m_lg = fun Γε Γx =>
      (1 / (d + 1 : ℝ)) •
        ((∑ qx : Fin d → Fin (m_lg + 1), tensorWeightSpace d m_lg qx • Γε qx) +
          ∑ ℓ : Fin d, ∑ q : FaceIndex d m_lg ℓ, tensorWeightFace K m_lg ℓ q • Γx ℓ q) := by rfl

/-- Exact algebraic identity confirming Eq. (1674): when energy- and spatial-direction quadratures
agree on `U_K`, `uExplicitStep` equals `U_K + cHat * dt * T_K`. -/
theorem uExplicitStep_eq_forwardEuler {d : ℕ} (K : DGElement d) (m_lg : ℕ) (cHat dt : ℝ)
    (U_K : MomentPair) (Uε ΔFε : (Fin d → Fin (m_lg + 1)) → MomentPair)
    (Ux ΔFx : (ℓ : Fin d) → FaceIndex d m_lg ℓ → MomentPair)
    (hUε : ∑ qx : Fin d → Fin (m_lg + 1), tensorWeightSpace d m_lg qx • Uε qx = U_K)
    (hUx : ∀ ℓ : Fin d, ∑ q : FaceIndex d m_lg ℓ, tensorWeightFace K m_lg ℓ q • Ux ℓ q = U_K) :
    uExplicitStep K m_lg
        (fun qx => Uε qx - (((d + 1 : ℝ) * cHat * dt) / K.energyVol) • ΔFε qx)
        (fun ℓ q => Ux ℓ q - (((d + 1 : ℝ) * cHat * dt) / K.dx ℓ) • ΔFx ℓ q) =
      U_K -
        (cHat * dt / K.energyVol) •
          (∑ qx : Fin d → Fin (m_lg + 1), tensorWeightSpace d m_lg qx • ΔFε qx) -
        ∑ ℓ : Fin d, (cHat * dt / K.dx ℓ) •
          (∑ q : FaceIndex d m_lg ℓ, tensorWeightFace K m_lg ℓ q • ΔFx ℓ q) := by
  have hd : (d + 1 : ℝ) ≠ 0 := by positivity
  rw [uExplicitStep_def]; dsimp only
  simp only [smul_sub, Finset.sum_sub_distrib]
  have h1 :
      ∑ qx : Fin d → Fin (m_lg + 1),
          tensorWeightSpace d m_lg qx • (((d + 1 : ℝ) * cHat * dt / K.energyVol) • ΔFε qx) =
        ((d + 1 : ℝ) * cHat * dt / K.energyVol) •
          ∑ qx : Fin d → Fin (m_lg + 1), tensorWeightSpace d m_lg qx • ΔFε qx := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [smul_comm]
  have h2 : ∀ ℓ : Fin d,
      ∑ q : FaceIndex d m_lg ℓ,
          tensorWeightFace K m_lg ℓ q • (((d + 1 : ℝ) * cHat * dt / K.dx ℓ) • ΔFx ℓ q) =
        ((d + 1 : ℝ) * cHat * dt / K.dx ℓ) •
          ∑ q : FaceIndex d m_lg ℓ, tensorWeightFace K m_lg ℓ q • ΔFx ℓ q := fun _ => by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [smul_comm]
  simp_rw [h1, h2, hUε, hUx]
  have hdU : d • U_K = (d : ℝ) • U_K := (Nat.cast_smul_eq_nsmul ℝ d U_K).symm
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdU]
  set Sε := ∑ qx : Fin d → Fin (m_lg + 1), tensorWeightSpace d m_lg qx • ΔFε qx
  set Sx := fun ℓ : Fin d => ∑ q : FaceIndex d m_lg ℓ, tensorWeightFace K m_lg ℓ q • ΔFx ℓ q
  have hcomb :
      (U_K - ((d + 1 : ℝ) * cHat * dt / K.energyVol) • Sε) +
        ((d : ℝ) • U_K - ∑ ℓ : Fin d, ((d + 1 : ℝ) * cHat * dt / K.dx ℓ) • Sx ℓ) =
      (d + 1 : ℝ) • U_K - ((d + 1 : ℝ) * cHat * dt / K.energyVol) • Sε -
        ∑ ℓ : Fin d, ((d + 1 : ℝ) * cHat * dt / K.dx ℓ) • Sx ℓ := by rw [add_smul, one_smul]; abel
  rw [hcomb, smul_sub, smul_sub, smul_smul, smul_smul,
    show (1 / (d + 1 : ℝ)) * (d + 1 : ℝ) = 1 by field_simp [hd], one_smul,
    show (1 / (d + 1 : ℝ)) * ((d + 1 : ℝ) * cHat * dt / K.energyVol) =
      cHat * dt / K.energyVol by field_simp [hd]]
  congr 1
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun ℓ _ => by
    rw [smul_smul, show (1 / (d + 1 : ℝ)) * ((d + 1 : ℝ) * cHat * dt / K.dx ℓ) =
      cHat * dt / K.dx ℓ by field_simp [hd]]

/-- Explicit Shu–Osher stage combination
`U_{\mathrm{Ex}}^{(i)} = \sum_{j=0}^{i-1} c_{ij} U_K^{(ij)}` (Eq. 1363). -/
def uStageExplicit {s : ℕ} (S : ShuOsherIMEX s) (i : Fin s)
    (U_ij : Fin s → MomentPair) : MomentPair :=
  ∑ j ∈ Finset.univ.filter (· ≤ i), S.c i j • U_ij j

lemma uStageExplicit_def {s : ℕ} (S : ShuOsherIMEX s) (i : Fin s) :
    uStageExplicit S i =
      fun U_ij => ∑ j ∈ Finset.univ.filter (· ≤ i), S.c i j • U_ij j := by rfl

end
end

end Papers.arxiv_2501_06388
