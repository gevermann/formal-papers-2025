module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2504_05861.MilnorThom
public import Papers.arxiv_2504_05861.Defs
public import Mathlib.Algebra.MvPolynomial.CommRing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Sard.OutermostStratum
import TauCeti.Geometry.RealAlgebraic.Stack.Delineation

/-!
# Solymosi–Tao Crossing Bound (`[ST12]`, Theorem A.2)

This module proves the crossing bound for polynomial zero sets and semialgebraic sets across
connected components of `ℝ^D \ Z(f)`:

1. **Solymosi–Tao Crossing Bound** (`card_crossed_components_by_polyZeroSet_le`): the zero set
   `Z(h)` of a polynomial of degree `≤ Δ` crosses at most
   `2 * D * Δ * (2 * Δ * r + 2 * Δ ^ 2 + 1) ^ (D - 1)` connected components of `ℝ^D \ Z(f)`.
2. **Semialgebraic Crossing Bound** (`card_crossed_components_by_semialgebraic_le`): a
   semialgebraic set of complexity `(s, Δ)` crosses at most
   `s * 2 * D * Δ * (2 * Δ * r + 2 * Δ ^ 2 + 1) ^ (D - 1)` connected components of `ℝ^D \ Z(f)`.
-/

namespace Papers.arxiv_2504_05861

public section

/-! ### 4. Solymosi–Tao Crossing Bound (`[ST12]`, Theorem A.2) -/

section SolymosiTao

/-- `finSuccEquiv` sends constant polynomials `MvPolynomial.C c` to
`Polynomial.C (MvPolynomial.C c)`. -/
private lemma finSuccEquiv_C_eq {d : ℕ} (c : ℝ) :
    MvPolynomial.finSuccEquiv ℝ d (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  have h := RingHom.congr_fun (MvPolynomial.finSuccEquiv_comp_C_eq_C (R := ℝ) d) c
  simpa using congrArg (MvPolynomial.finSuccEquiv ℝ d) h.symm

/-- Degree of each coefficient of `MvPolynomial.finSuccEquiv ℝ d p`. -/
private lemma totalDegree_coeff_finSuccEquiv_le {d : ℕ} (p : MvPolynomial (Fin (d + 1)) ℝ)
    (t : ℕ) :
    ((MvPolynomial.finSuccEquiv ℝ d p).coeff t).totalDegree ≤ p.totalDegree - t := by
  by_cases h0 : (MvPolynomial.finSuccEquiv ℝ d p).coeff t = 0
  · simp [h0]
  · have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le p t h0
    omega

/-- Derivative of `finSuccEquiv ℝ d p` equals `finSuccEquiv ℝ d (pderiv 0 p)`. -/
private lemma derivative_finSuccEquiv {d : ℕ} (p : MvPolynomial (Fin (d + 1)) ℝ) :
    (MvPolynomial.finSuccEquiv ℝ d p).derivative =
      MvPolynomial.finSuccEquiv ℝ d (MvPolynomial.pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp [finSuccEquiv_C_eq]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
      map_add, map_mul, map_mul]
    cases i using Fin.cases with
    | zero =>
      simp [MvPolynomial.finSuccEquiv_X_zero]
    | succ j =>
      simp [MvPolynomial.finSuccEquiv_X_succ]

/-- Leading coefficient of `finSuccEquiv ℝ d p` in degree `k` when `p.totalDegree ≤ k` is the
constant `C (p.coeff (Finsupp.single 0 k))`. -/
private lemma coeff_finSuccEquiv_of_totalDegree_le {d k : ℕ}
    {p : MvPolynomial (Fin (d + 1)) ℝ} (hp : p.totalDegree ≤ k) :
    (MvPolynomial.finSuccEquiv ℝ d p).coeff k =
      MvPolynomial.C (p.coeff (Finsupp.single 0 k)) := by
  ext α
  rw [MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_C]
  by_cases hα0 : α = 0
  · subst hα0
    have hcons : Finsupp.cons k (0 : Fin d →₀ ℕ) = Finsupp.single 0 k := by
      ext i; cases i using Fin.cases <;> simp
    simp [hcons]
  · simp only [show 0 ≠ α from Ne.symm hα0, ↓reduceIte]
    by_contra hnz
    have hmem : Finsupp.cons k α ∈ p.support := MvPolynomial.mem_support_iff.mpr hnz
    have hdeg := (MvPolynomial.le_totalDegree hmem).trans hp
    have hpos : 0 < α.sum fun _ e ↦ e := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
        by_contra hall; push Not at hall; exact hα0 (Finsupp.ext hall)
      have h1 : 0 < α i := Nat.pos_of_ne_zero hi
      exact lt_of_lt_of_le h1 (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    have hcons : (Finsupp.cons k α).sum (fun _ e ↦ e) = k + α.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
        Fin.sum_univ_succ]
      simp
    omega

/-- `natDegree` of `finSuccEquiv ℝ d p` is at most `p.totalDegree`. -/
private lemma natDegree_finSuccEquiv_le {d : ℕ} (p : MvPolynomial (Fin (d + 1)) ℝ) :
    (MvPolynomial.finSuccEquiv ℝ d p).natDegree ≤ p.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun t ht ↦ ?_
  ext α
  simp only [MvPolynomial.finSuccEquiv_coeff_coeff, AddMonoidAlgebra.coeff_zero,
    Finsupp.coe_zero, Pi.zero_apply]
  by_contra hnz
  have hmem : Finsupp.cons t α ∈ p.support := MvPolynomial.mem_support_iff.mpr hnz
  have hdeg := MvPolynomial.le_totalDegree hmem
  have hcons : (Finsupp.cons t α).sum (fun _ e ↦ e) = t + α.sum (fun _ e ↦ e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
      Fin.sum_univ_succ]
    simp
  omega

/-- A set `S` **crosses** a cell `C` if both `C ∩ S` and `C \ S` are nonempty (`main.tex:389`). -/
@[expose] def Crosses {α : Type*} (S C : Set α) : Prop :=
  (C ∩ S).Nonempty ∧ (C \ S).Nonempty

/-- **Solymosi–Tao Crossing Bound** (`[ST12]`, Theorem A.2, cited at `main.tex:393`):
for `D ≥ 1`, any `f : MvPolynomial (Fin D) ℝ` of degree `≤ r`, and any `h : MvPolynomial (Fin D) ℝ`
of degree `≤ Δ`, the number of pairwise distinct connected components of `ℝ^D \ Z(f)` crossed by
`Z(h)` is at most `2 * D * Δ * (2 * Δ * r + 2 * Δ ^ 2 + 1) ^ (D - 1)`. -/
theorem card_crossed_components_by_polyZeroSet_le {D r Δ : ℕ} (hD : 1 ≤ D)
    (f : MvPolynomial (Fin D) ℝ) (hf_deg : f.totalDegree ≤ r)
    (h : MvPolynomial (Fin D) ℝ) (hh_deg : h.totalDegree ≤ Δ)
    (X : Finset (Fin D → ℝ))
    (hX_nz : ∀ x ∈ X, x ∈ (polyZeroSet f)ᶜ)
    (hX_disj : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      connectedComponentIn (polyZeroSet f)ᶜ x ≠ connectedComponentIn (polyZeroSet f)ᶜ y)
    (hX_cross : ∀ x ∈ X, Crosses (polyZeroSet h) (connectedComponentIn (polyZeroSet f)ᶜ x)) :
    X.card ≤ 2 * D * Δ * (2 * Δ * r + 2 * Δ ^ 2 + 1) ^ (D - 1) := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · simp
  -- If `h.totalDegree = 0`, `h` is constant, so `Z(h)` is `∅` or `univ` and crosses zero cells.
  by_cases hk0 : h.totalDegree = 0
  · exfalso
    obtain ⟨x₀, hx₀⟩ := hXne
    obtain ⟨⟨a, _, ha0⟩, ⟨b, _, hb0⟩⟩ := hX_cross x₀ hx₀
    have hconst : h = MvPolynomial.C (MvPolynomial.constantCoeff h) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hk0
    rw [hconst] at ha0 hb0
    exact hb0 (by simpa [mem_polyZeroSet_iff] using ha0)
  have hk_pos : 1 ≤ h.totalDegree := Nat.pos_of_ne_zero hk0
  have hΔ_pos : 1 ≤ Δ := hk_pos.trans hh_deg
  -- Handle `D = 1` directly: `Z(h)` has at most `Δ` points, each in at most one component!
  rcases D with _ | d
  · omega
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · -- `D = 1`: `h` has at most `Δ` real roots, and each crossed component contains a distinct root!
    let p : Polynomial ℝ := MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) h
    have hp_eval_all : ∀ (q : MvPolynomial (Fin 1) ℝ) (z : Fin 1 → ℝ),
        (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℝ)) q).eval (z 0) =
          MvPolynomial.eval z q := by
      intro q z
      induction q using MvPolynomial.induction_on with
      | C c => simp
      | add a b ha hb => simp [ha, hb]
      | mul_X a i ha => simp [Fin.eq_zero i, ha]
    have hp_eval : ∀ z : Fin 1 → ℝ, p.eval (z 0) = MvPolynomial.eval z h := hp_eval_all h
    have hp_ne : p ≠ 0 := by
      intro h0
      obtain ⟨x₀, hx₀⟩ := hXne
      obtain ⟨_, ⟨b, _, hb0⟩⟩ := hX_cross x₀ hx₀
      apply hb0
      change MvPolynomial.eval b h = 0
      rw [← hp_eval b, h0, Polynomial.eval_zero]
    have hp_deg : p.natDegree ≤ Δ := by
      have h1 : p = (MvPolynomial.finSuccEquiv ℝ 0 h).map (MvPolynomial.eval Fin.elim0) := by
        apply Polynomial.funext; intro t
        rw [← MvPolynomial.eval_eq_eval_mv_eval' Fin.elim0 t h, ← hp_eval (Fin.cons t Fin.elim0)]
        rfl
      rw [h1]
      exact Polynomial.natDegree_map_le.trans ((natDegree_finSuccEquiv_le h).trans hh_deg)
    have hpick : ∀ x : X, ∃ a ∈ connectedComponentIn (polyZeroSet f)ᶜ x.1, a ∈ polyZeroSet h :=
      fun x ↦ (hX_cross x.1 x.2).1
    choose a ha_comp ha_zero using hpick
    have ha_inj : Function.Injective (fun x : X ↦ a x 0) := by
      intro x₁ x₂ heq
      have ha_eq : a x₁ = a x₂ := funext fun i ↦ by rw [Fin.eq_zero i]; exact heq
      by_contra hne
      have h1 : connectedComponentIn (polyZeroSet f)ᶜ x₁.1 =
          connectedComponentIn (polyZeroSet f)ᶜ (a x₁) := connectedComponentIn_eq (ha_comp x₁)
      have h2 : connectedComponentIn (polyZeroSet f)ᶜ x₂.1 =
          connectedComponentIn (polyZeroSet f)ᶜ (a x₂) := connectedComponentIn_eq (ha_comp x₂)
      rw [ha_eq] at h1
      exact hX_disj x₁.1 x₁.2 x₂.1 x₂.2 (Subtype.coe_ne_coe.mpr hne) (h1.trans h2.symm)
    have hsub : (Finset.univ.image fun x : X ↦ a x 0) ⊆ p.roots.toFinset := by
      intro t ht
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot, hp_eval]
      exact ha_zero x
    calc X.card = (Finset.univ.image fun x : X ↦ a x 0).card := by
          rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_coe]
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
      _ ≤ Δ := hp_deg
      _ ≤ 2 * (0 + 1) * Δ * (2 * Δ * r + 2 * Δ ^ 2 + 1) ^ (0 + 1 - 1) := by
          simp; omega
  -- General case `D = d + 1` with `d ≥ 1`.
  -- Step 1: apply invertible linear change of coordinates `A` so `h̃ = substLin A h` is monic
  -- (up to nonzero constant) of degree `k = h.totalDegree` in EVERY coordinate `j : Fin (d + 1)`.
  obtain ⟨A, hA_bij, hA_monic⟩ := exists_invertible_allAxes_monic hk_pos
  let eLin : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ) :=
    (LinearEquiv.ofBijective A.mulVecLin hA_bij).toContinuousLinearEquiv
  let eHomeo : (Fin (d + 1) → ℝ) ≃ₜ (Fin (d + 1) → ℝ) := eLin.toHomeomorph
  let f' : MvPolynomial (Fin (d + 1)) ℝ := substLin A f
  let h' : MvPolynomial (Fin (d + 1)) ℝ := substLin A h
  let k : ℕ := h.totalDegree
  have hf'_deg : f'.totalDegree ≤ r := (totalDegree_substLin_le A f).trans hf_deg
  have hh'_deg : h'.totalDegree ≤ k := totalDegree_substLin_le A h
  have hf'_ne : f' ≠ 0 := by
    intro h0
    obtain ⟨x₀, hx₀⟩ := hXne
    have hnz : MvPolynomial.eval x₀ f ≠ 0 := hX_nz x₀ hx₀
    have hev : MvPolynomial.eval (eHomeo.symm x₀) f' =
        MvPolynomial.eval (A.mulVec (eHomeo.symm x₀)) f := eval_substLin A f (eHomeo.symm x₀)
    have hmv : A.mulVec (eHomeo.symm x₀) = x₀ := eHomeo.apply_symm_apply x₀
    rw [hmv, h0, map_zero] at hev
    exact hnz hev.symm
  -- Transport `X` across `eHomeo.symm` to `X'`.
  let X' : Finset (Fin (d + 1) → ℝ) := X.image eHomeo.symm
  have hX'_card : X'.card = X.card := Finset.card_image_of_injective X eHomeo.symm.injective
  have hcomp_img : ∀ x : Fin (d + 1) → ℝ, x ∈ (polyZeroSet f)ᶜ →
      eHomeo '' connectedComponentIn (polyZeroSet f')ᶜ (eHomeo.symm x) =
        connectedComponentIn (polyZeroSet f)ᶜ x := by
    intro x hx
    have himg : eHomeo '' (polyZeroSet f')ᶜ = (polyZeroSet f)ᶜ := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        change MvPolynomial.eval (A.mulVec z) f ≠ 0
        rw [← eval_substLin]; exact hz
      · intro hy
        refine ⟨eHomeo.symm y, ?_, eHomeo.apply_symm_apply y⟩
        change MvPolynomial.eval (eHomeo.symm y) f' ≠ 0
        rw [eval_substLin, show A.mulVec (eHomeo.symm y) = y from eHomeo.apply_symm_apply y]
        exact hy
    have hx' : eHomeo.symm x ∈ (polyZeroSet f')ᶜ := by
      change MvPolynomial.eval (eHomeo.symm x) f' ≠ 0
      rw [eval_substLin, show A.mulVec (eHomeo.symm x) = x from eHomeo.apply_symm_apply x]
      exact hx
    have h1 := eHomeo.image_connectedComponentIn (s := (polyZeroSet f')ᶜ) hx'
    simpa [himg, eHomeo.apply_symm_apply] using h1
  have hX'_nz : ∀ x' ∈ X', x' ∈ (polyZeroSet f')ᶜ := by
    intro x' hx'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    have hnz : MvPolynomial.eval x f ≠ 0 := hX_nz x hx
    change MvPolynomial.eval (eHomeo.symm x) f' ≠ 0
    rw [eval_substLin]
    have : A.mulVec (eHomeo.symm x) = x := eHomeo.apply_symm_apply x
    rwa [this]
  have hX'_disj : ∀ x₁ ∈ X', ∀ x₂ ∈ X', x₁ ≠ x₂ →
      connectedComponentIn (polyZeroSet f')ᶜ x₁ ≠ connectedComponentIn (polyZeroSet f')ᶜ x₂ := by
    intro x₁ hx₁ x₂ hx₂ hne heq
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hx₂
    apply hX_disj y₁ hy₁ y₂ hy₂ (fun h ↦ hne (congrArg eHomeo.symm h))
    rw [← hcomp_img y₁ (hX_nz y₁ hy₁), ← hcomp_img y₂ (hX_nz y₂ hy₂), heq]
  have hX'_cross : ∀ x' ∈ X',
    Crosses (polyZeroSet h') (connectedComponentIn (polyZeroSet f')ᶜ x') := by
    intro x' hx'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨⟨a, haC, ha0⟩, ⟨b, hbC, hb0⟩⟩ := hX_cross x hx
    rw [← hcomp_img x (hX_nz x hx)] at haC hbC
    obtain ⟨a', ha'C, rfl⟩ := haC
    obtain ⟨b', hb'C, rfl⟩ := hbC
    refine ⟨⟨a', ha'C, ?_⟩, ⟨b', hb'C, ?_⟩⟩
    · change MvPolynomial.eval a' h' = 0; rw [eval_substLin]; exact ha0
    · change MvPolynomial.eval b' h' ≠ 0; rw [eval_substLin]; exact hb0
  have hX'ne : X'.Nonempty := hXne.image _
  -- Step 2: pick `δ₀ = min_{x' ∈ X'} |eval b_{x'} h'| > 0`, and pick ONE good `ε ∈ (0, δ₀)`
  -- avoiding critical values of `±h'` AND avoiding the finitely many `ε` where any resultant
  -- `Res_j(h' ∓ ε, f')` or `Res_j(h' ∓ ε, ∂_j h')` vanishes identically!
  have hpick_b : ∀ x' : X', ∃ b ∈ connectedComponentIn (polyZeroSet f')ᶜ x'.1,
      MvPolynomial.eval b h' ≠ 0 := fun x' ↦ (hX'_cross x'.1 x'.2).2
  choose bx hbx_C hbx_nz using hpick_b
  let δ₀ : ℝ := (Finset.univ : Finset X').inf' (Finset.univ_nonempty_iff.mpr hX'ne.coe_sort)
    fun x' ↦ |MvPolynomial.eval (bx x') h'|
  have hδ₀_pos : 0 < δ₀ := by
    rw [Finset.lt_inf'_iff]
    intro x' _; exact abs_pos.mpr (hbx_nz x')
  -- For each axis `j : Fin (d + 1)`, define the coordinate-swapped polynomials `f_j`, `h_j`
  -- putting axis `j` in slot `0` so `finSuccEquiv` applies cleanly!
  let swapj (j : Fin (d + 1)) : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 j
  let fj (j : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) ℝ := MvPolynomial.rename (swapj j) f'
  let hj (j : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) ℝ := MvPolynomial.rename (swapj j) h'
  have hfj_deg : ∀ j, (fj j).totalDegree ≤ r := fun j ↦
    (MvPolynomial.totalDegree_rename_le _ _).trans hf'_deg
  have hhj_deg : ∀ j, (hj j).totalDegree ≤ k := fun j ↦
    (MvPolynomial.totalDegree_rename_le _ _).trans hh'_deg
  have hhj_lc_ne : ∀ j, (hj j).coeff (Finsupp.single 0 k) ≠ 0 := by
    intro j
    have heq : (hj j).coeff (Finsupp.single 0 k) = h'.coeff (Finsupp.single j k) := by
      have hmap : Finsupp.single 0 k = Finsupp.mapDomain (swapj j) (Finsupp.single j k) := by
        rw [Finsupp.mapDomain_single]; simp [swapj]
      rw [hmap]
      exact MvPolynomial.coeff_rename_mapDomain _ (swapj j).injective _ _
    rw [heq]
    exact hA_monic j
  -- For each `j` and `ε : ℝ`, define univariate-in-slot-0 polynomials and resultants in `ℝ[x']`.
  let hUni (j : Fin (d + 1)) (ε : ℝ) : Polynomial (MvPolynomial (Fin d) ℝ) :=
    MvPolynomial.finSuccEquiv ℝ d (hj j - MvPolynomial.C ε)
  let fUni (j : Fin (d + 1)) : Polynomial (MvPolynomial (Fin d) ℝ) :=
    MvPolynomial.finSuccEquiv ℝ d (fj j)
  let dhUni (j : Fin (d + 1)) : Polynomial (MvPolynomial (Fin d) ℝ) :=
    (MvPolynomial.finSuccEquiv ℝ d (hj j)).derivative
  let resF (j : Fin (d + 1)) (ε : ℝ) : MvPolynomial (Fin d) ℝ :=
    Polynomial.resultant (hUni j ε) (fUni j) k r
  let resD (j : Fin (d + 1)) (ε : ℝ) : MvPolynomial (Fin d) ℝ :=
    Polynomial.resultant (hUni j ε) (dhUni j) k (k - 1)
  -- Leading coeff of `hUni j ε` in degree `k` is the nonzero constant `C (lc j)`!
  have hhUni_deg : ∀ j ε, (hUni j ε).natDegree ≤ k := fun j ε ↦ by
    refine (natDegree_finSuccEquiv_le _).trans ?_
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hhj_deg j) (by simp))
  have hhUni_lc : ∀ j ε, (hUni j ε).coeff k =
      MvPolynomial.C ((hj j).coeff (Finsupp.single 0 k)) := by
    intro j ε
    have hdeg_le : (hj j - MvPolynomial.C ε).totalDegree ≤ k :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le (hhj_deg j) (by simp))
    rw [coeff_finSuccEquiv_of_totalDegree_le hdeg_le]
    congr 1
    have hne0 : (0 : Fin (d + 1) →₀ ℕ) ≠ Finsupp.single 0 k := by
      intro h0
      have := congrArg (fun m : Fin (d + 1) →₀ ℕ ↦ m 0) h0
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_same] at this
      omega
    simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, hne0, ↓reduceIte, sub_zero]
  have hdhUni_lc : ∀ j, (dhUni j).coeff (k - 1) =
      MvPolynomial.C ((k : ℝ) * (hj j).coeff (Finsupp.single 0 k)) := by
    intro j
    dsimp only [dhUni]
    rw [Polynomial.coeff_derivative]
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1, coeff_finSuccEquiv_of_totalDegree_le (hhj_deg j)]
    have hk_cast : ((k - 1 : ℕ) : MvPolynomial (Fin d) ℝ) + 1 = MvPolynomial.C (k : ℝ) := by
      rw [← Nat.cast_add_one, hk1, MvPolynomial.C_eq_natCast]
    rw [hk_cast, ← map_mul, mul_comm]
  -- For each `j`, only FINITELY MANY `ε : ℝ` make `resF j ε = 0` or `resD j ε = 0`!
  have hfin_bad_res : ∀ j : Fin (d + 1),
      {ε : ℝ | resF j ε = 0 ∨ resD j ε = 0}.Finite := by
    intro j
    have hfj_ne : fj j ≠ 0 := fun h0 ↦ hf'_ne <|
      (MvPolynomial.rename_injective _ (swapj j).injective) (by simpa [fj] using h0)
    obtain ⟨z₀, _, hz₀⟩ := exists_eval_ne_zero_of_isOpen hfj_ne isOpen_univ Set.univ_nonempty
    let a' : Fin d → ℝ := Fin.tail z₀
    let qf : Polynomial ℝ := (fUni j).map (MvPolynomial.eval a')
    have hqf_ne : qf ≠ 0 := by
      intro h0
      have hev := MvPolynomial.eval_eq_eval_mv_eval' a' (z₀ 0) (fj j)
      have h1 : qf.eval (z₀ 0) = MvPolynomial.eval z₀ (fj j) := by
        simpa [qf, fUni, a', Fin.cons_self_tail] using hev.symm
      rw [h0, Polynomial.eval_zero] at h1
      exact hz₀ h1.symm
    let qh : Polynomial ℝ := (MvPolynomial.finSuccEquiv ℝ d (hj j)).map (MvPolynomial.eval a')
    have hqh_deg : qh.natDegree = k := by
      apply le_antisymm
      · exact Polynomial.natDegree_map_le.trans
          ((natDegree_finSuccEquiv_le _).trans (hhj_deg j))
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [Polynomial.coeff_map, coeff_finSuccEquiv_of_totalDegree_le (hhj_deg j),
          MvPolynomial.eval_C]
        exact hhj_lc_ne j
    have hqdh_ne : qh.derivative ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff (k - 1)) h0
      rw [Polynomial.coeff_derivative, show k - 1 + 1 = k by omega, Polynomial.coeff_zero] at hc
      have hlc : qh.coeff k ≠ 0 := by
        rw [Polynomial.coeff_map, coeff_finSuccEquiv_of_totalDegree_le (hhj_deg j),
          MvPolynomial.eval_C]
        exact hhj_lc_ne j
      have hknz : ((k - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      exact mul_ne_zero hlc hknz hc
    -- Every `ε` with `resF j ε = 0` equals `qh.aeval w` for some complex root `w` of `qf`!
    -- Every `ε` with `resD j ε = 0` equals `qh.aeval w` for some complex root `w` of
    -- `qh.derivative`!
    let RootsC : Finset ℂ := (qf.map (algebraMap ℝ ℂ)).roots.toFinset ∪
      (qh.derivative.map (algebraMap ℝ ℂ)).roots.toFinset
    let BadC : Finset ℂ := RootsC.image fun w ↦ (qh.map (algebraMap ℝ ℂ)).eval w
    refine ((BadC.preimage (algebraMap ℝ ℂ) (fun x _ y _ h ↦
      Complex.ofReal_injective h)).finite_toSet).subset fun ε hε ↦ ?_
    refine Finset.mem_coe.mpr (Finset.mem_preimage.mpr ?_)
    let pε : Polynomial ℝ := (hUni j ε).map (MvPolynomial.eval a')
    have hpε_eq : pε = qh - Polynomial.C ε := by
      simp [pε, qh, hUni, Polynomial.map_sub, finSuccEquiv_C_eq]
    have hpε_deg : pε.natDegree = k := by
      apply le_antisymm
      · exact Polynomial.natDegree_map_le.trans (hhUni_deg j ε)
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [Polynomial.coeff_map, hhUni_lc j ε, MvPolynomial.eval_C]
        exact hhj_lc_ne j
    have hpε_lc : pε.coeff k ≠ 0 := by
      rw [Polynomial.coeff_map, hhUni_lc j ε, MvPolynomial.eval_C]
      exact hhj_lc_ne j
    rcases hε with hF0 | hD0
    · have hres0 : Polynomial.resultant pε qf k r = 0 := by
        have := congrArg (MvPolynomial.eval a') hF0
        rw [map_zero] at this
        simpa [resF, pε, qf, Polynomial.resultant_map_map] using this
      have hqf_deg : qf.natDegree ≤ r :=
        Polynomial.natDegree_map_le.trans ((natDegree_finSuccEquiv_le _).trans (hfj_deg j))
      have hres_nat : Polynomial.resultant pε qf pε.natDegree qf.natDegree = 0 := by
        rw [hpε_deg]
        have hadd := Polynomial.resultant_add_right_deg (f := pε) (g := qf) (m := k)
          (n := qf.natDegree) (r - qf.natDegree) le_rfl
        rw [Nat.add_sub_cancel' hqf_deg, hres0] at hadd
        exact (mul_eq_zero.mp hadd.symm).resolve_left (pow_ne_zero _ hpε_lc)
      have hnotcop : ¬ IsCoprime pε qf := ((Polynomial.resultant_eq_zero_iff).mp hres_nat).2
      have hnotcopC : ¬ IsCoprime (pε.map (algebraMap ℝ ℂ)) (qf.map (algebraMap ℝ ℂ)) := by
        intro hcopC
        have hresC := Polynomial.resultant_ne_zero _ _ hcopC
        have hmap := Polynomial.resultant_map_map (algebraMap ℝ ℂ) (f := pε) (g := qf)
          (m := pε.natDegree) (n := qf.natDegree)
        rw [Polynomial.natDegree_map_eq_of_injective (p := pε) Complex.ofReal_injective,
          Polynomial.natDegree_map_eq_of_injective (p := qf) Complex.ofReal_injective] at hresC
        rw [hres_nat, map_zero] at hmap
        exact hresC hmap
      -- Non-coprime polynomials over `ℂ` share a complex root `w`!
      let gC := EuclideanDomain.gcd (pε.map (algebraMap ℝ ℂ)) (qf.map (algebraMap ℝ ℂ))
      have hgC_deg : 0 < gC.degree := by
        by_contra hle
        push Not at hle
        have hunit : IsUnit gC := by
          have hg0 : gC ≠ 0 := by
            intro h0
            have := EuclideanDomain.gcd_eq_zero_iff.mp h0
            exact hqf_ne (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
              (by rw [this.2, Polynomial.map_zero]))
          exact Polynomial.isUnit_iff_degree_eq_zero.mpr
            (le_antisymm hle (Polynomial.zero_le_degree_iff.mpr hg0))
        obtain ⟨u, hu⟩ := hunit
        let pC := pε.map (algebraMap ℝ ℂ)
        let qC := qf.map (algebraMap ℝ ℂ)
        refine hnotcopC ⟨EuclideanDomain.gcdA pC qC * ↑u⁻¹,
          EuclideanDomain.gcdB pC qC * ↑u⁻¹, ?_⟩
        calc EuclideanDomain.gcdA pC qC * ↑u⁻¹ * pC + EuclideanDomain.gcdB pC qC * ↑u⁻¹ * qC
            = (pC * EuclideanDomain.gcdA pC qC + qC * EuclideanDomain.gcdB pC qC) * ↑u⁻¹ := by ring
          _ = gC * ↑u⁻¹ := by rw [← EuclideanDomain.gcd_eq_gcd_ab pC qC]
          _ = 1 := by rw [← hu, Units.mul_inv]
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_root gC (ne_of_gt hgC_deg)
      have hw_p : (pε.map (algebraMap ℝ ℂ)).IsRoot w := by
        obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left
          (pε.map (algebraMap ℝ ℂ)) (qf.map (algebraMap ℝ ℂ))
        rw [Polynomial.IsRoot, hq, Polynomial.eval_mul, hw.eq_zero, zero_mul]
      have hw_q : (qf.map (algebraMap ℝ ℂ)).IsRoot w := by
        obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right
          (pε.map (algebraMap ℝ ℂ)) (qf.map (algebraMap ℝ ℂ))
        rw [Polynomial.IsRoot, hq, Polynomial.eval_mul, hw.eq_zero, zero_mul]
      have hw_mem : w ∈ RootsC := Finset.mem_union_left _ <| Multiset.mem_toFinset.mpr <|
        (Polynomial.mem_roots (Polynomial.map_ne_zero hqf_ne)).mpr hw_q
      refine Finset.mem_image.mpr ⟨w, hw_mem, ?_⟩
      rw [hpε_eq, Polynomial.map_sub, Polynomial.map_C] at hw_p
      simpa [Polynomial.IsRoot, sub_eq_zero] using hw_p
    · have hres0 : Polynomial.resultant pε qh.derivative k (k - 1) = 0 := by
        have := congrArg (MvPolynomial.eval a') hD0
        rw [map_zero] at this
        have hdh_map : (dhUni j).map (MvPolynomial.eval a') = qh.derivative := by
          simp [dhUni, qh, Polynomial.derivative_map]
        dsimp only [resD, pε] at this ⊢
        rw [← hdh_map, Polynomial.resultant_map_map]
        exact this
      have hqdh_deg : qh.derivative.natDegree = k - 1 := by
        apply le_antisymm
        · exact (Polynomial.natDegree_derivative_le qh).trans (by rw [hqh_deg])
        · refine Polynomial.le_natDegree_of_ne_zero ?_
          rw [Polynomial.coeff_derivative, show k - 1 + 1 = k by omega]
          have hlc : qh.coeff k ≠ 0 := by
            rw [Polynomial.coeff_map, coeff_finSuccEquiv_of_totalDegree_le (hhj_deg j),
              MvPolynomial.eval_C]
            exact hhj_lc_ne j
          exact mul_ne_zero hlc (by positivity)
      have hres_nat : Polynomial.resultant pε qh.derivative pε.natDegree
          qh.derivative.natDegree = 0 := by
        rwa [hpε_deg, hqdh_deg]
      have hnotcop : ¬ IsCoprime pε qh.derivative :=
        ((Polynomial.resultant_eq_zero_iff).mp hres_nat).2
      have hnotcopC : ¬ IsCoprime (pε.map (algebraMap ℝ ℂ))
          (qh.derivative.map (algebraMap ℝ ℂ)) := by
        intro hcopC
        have hresC := Polynomial.resultant_ne_zero _ _ hcopC
        have hmap := Polynomial.resultant_map_map (algebraMap ℝ ℂ) (f := pε) (g := qh.derivative)
          (m := pε.natDegree) (n := qh.derivative.natDegree)
        rw [Polynomial.natDegree_map_eq_of_injective (p := pε) Complex.ofReal_injective,
          Polynomial.natDegree_map_eq_of_injective (p := qh.derivative) Complex.ofReal_injective]
          at hresC
        rw [hres_nat, map_zero] at hmap
        exact hresC hmap
      let gC := EuclideanDomain.gcd (pε.map (algebraMap ℝ ℂ)) (qh.derivative.map (algebraMap ℝ ℂ))
      have hgC_deg : 0 < gC.degree := by
        by_contra hle; push Not at hle
        have hunit : IsUnit gC := by
          have hg0 : gC ≠ 0 := by
            intro h0
            have := EuclideanDomain.gcd_eq_zero_iff.mp h0
            exact hqdh_ne (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
              (by rw [this.2, Polynomial.map_zero]))
          exact Polynomial.isUnit_iff_degree_eq_zero.mpr
            (le_antisymm hle (Polynomial.zero_le_degree_iff.mpr hg0))
        obtain ⟨u, hu⟩ := hunit
        let pC := pε.map (algebraMap ℝ ℂ)
        let qC := qh.derivative.map (algebraMap ℝ ℂ)
        refine hnotcopC ⟨EuclideanDomain.gcdA pC qC * ↑u⁻¹,
          EuclideanDomain.gcdB pC qC * ↑u⁻¹, ?_⟩
        calc EuclideanDomain.gcdA pC qC * ↑u⁻¹ * pC + EuclideanDomain.gcdB pC qC * ↑u⁻¹ * qC
            = (pC * EuclideanDomain.gcdA pC qC + qC * EuclideanDomain.gcdB pC qC) * ↑u⁻¹ := by ring
          _ = gC * ↑u⁻¹ := by rw [← EuclideanDomain.gcd_eq_gcd_ab pC qC]
          _ = 1 := by rw [← hu, Units.mul_inv]
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_root gC (ne_of_gt hgC_deg)
      have hw_p : (pε.map (algebraMap ℝ ℂ)).IsRoot w := by
        obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left
          (pε.map (algebraMap ℝ ℂ)) (qh.derivative.map (algebraMap ℝ ℂ))
        rw [Polynomial.IsRoot, hq, Polynomial.eval_mul, hw.eq_zero, zero_mul]
      have hw_q : (qh.derivative.map (algebraMap ℝ ℂ)).IsRoot w := by
        obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right
          (pε.map (algebraMap ℝ ℂ)) (qh.derivative.map (algebraMap ℝ ℂ))
        rw [Polynomial.IsRoot, hq, Polynomial.eval_mul, hw.eq_zero, zero_mul]
      have hw_mem : w ∈ RootsC := Finset.mem_union_right _ <| Multiset.mem_toFinset.mpr <|
        (Polynomial.mem_roots (Polynomial.map_ne_zero hqdh_ne)).mpr hw_q
      refine Finset.mem_image.mpr ⟨w, hw_mem, ?_⟩
      rw [hpε_eq, Polynomial.map_sub, Polynomial.map_C] at hw_p
      simpa [Polynomial.IsRoot, sub_eq_zero] using hw_p
  -- By Sard's theorem on `h'` and `-h'`, critical values of `±h'` have Lebesgue measure 0!
  let CritPos : Set ℝ := (fun z : Fin (d + 1) → ℝ ↦ MvPolynomial.eval z h') ''
    {z | ¬ Function.Surjective (fderiv ℝ (fun y ↦ MvPolynomial.eval y h') z)}
  have hCritPos_null : MeasureTheory.volume CritPos = 0 :=
    (contDiff_mvPolynomial_eval h').addHaar_image_criticalPoints_eq_zero (ν := MeasureTheory.volume)
      (by simp)
  let CritNeg : Set ℝ := (fun z : Fin (d + 1) → ℝ ↦ MvPolynomial.eval z (-h')) ''
    {z | ¬ Function.Surjective (fderiv ℝ (fun y ↦ MvPolynomial.eval y (-h')) z)}
  have hCritNeg_null : MeasureTheory.volume CritNeg = 0 :=
    (contDiff_mvPolynomial_eval (-h')).addHaar_image_criticalPoints_eq_zero
      (ν := MeasureTheory.volume) (by simp)
  let BadResPos : Set ℝ := ⋃ j : Fin (d + 1), {ε : ℝ | resF j ε = 0 ∨ resD j ε = 0}
  let BadResNeg : Set ℝ := (Neg.neg) '' BadResPos
  have hBadRes_null : MeasureTheory.volume (BadResPos ∪ BadResNeg) = 0 := by
    have hfin1 : BadResPos.Finite := Set.finite_iUnion hfin_bad_res
    have hfin2 : BadResNeg.Finite := hfin1.image _
    exact (hfin1.union hfin2).countable.measure_zero _
  let AllBad : Set ℝ := CritPos ∪ CritNeg ∪ (BadResPos ∪ BadResNeg)
  have hAllBad_null : MeasureTheory.volume AllBad = 0 := by
    refine MeasureTheory.measure_mono_null Set.Subset.rfl ?_
    rw [MeasureTheory.measure_union_null_iff, MeasureTheory.measure_union_null_iff]
    exact ⟨⟨hCritPos_null, hCritNeg_null⟩, hBadRes_null⟩
  have hIoo_pos : 0 < MeasureTheory.volume (Set.Ioo (0 : ℝ) δ₀) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
  have hdiff_ne : (Set.Ioo (0 : ℝ) δ₀ \ AllBad).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have h0 : MeasureTheory.volume (Set.Ioo (0 : ℝ) δ₀) = 0 :=
      MeasureTheory.measure_mono_null hemp hAllBad_null
    rw [h0] at hIoo_pos
    exact lt_irrefl 0 hIoo_pos
  obtain ⟨ε₀, ⟨hε₀_pos, hε₀_lt⟩, hε₀_good⟩ := hdiff_ne
  -- Step 3: for each `s : Bool` (`true` → `+ε₀`, `false` → `-ε₀`) and `j : Fin (d + 1)`,
  -- let `G s j := resF j (val s) * resD j (val s) ≠ 0`, degree `≤ Δ * r + Δ ^ 2`.
  let sVal (s : Bool) : ℝ := if s then ε₀ else -ε₀
  have hres_nz : ∀ (s : Bool) (j : Fin (d + 1)),
      resF j (sVal s) ≠ 0 ∧ resD j (sVal s) ≠ 0 := by
    intro s j
    cases s
    · simp only [sVal, Bool.false_eq_true, ↓reduceIte]
      by_contra hbad
      rw [not_and_or, not_not, not_not] at hbad
      exact hε₀_good (Or.inr (Or.inr ⟨-ε₀, Set.mem_iUnion.mpr ⟨j, hbad⟩, neg_neg ε₀⟩))
    · simp only [sVal, ↓reduceIte]
      by_contra hbad
      rw [not_and_or, not_not, not_not] at hbad
      exact hε₀_good (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨j, hbad⟩)))
  have hreg : ∀ (s : Bool) (z : Fin (d + 1) → ℝ), MvPolynomial.eval z h' = sVal s →
      ∃ j : Fin (d + 1), MvPolynomial.eval z (MvPolynomial.pderiv j h') ≠ 0 := by
    intro s z hz
    have hsurj : Function.Surjective (fderiv ℝ (fun y ↦ MvPolynomial.eval y h') z) := by
      by_contra hns
      cases s
      · simp only [sVal, Bool.false_eq_true, ↓reduceIte] at hz
        have hns' : ¬ Function.Surjective (fderiv ℝ (fun y ↦ MvPolynomial.eval y (-h')) z) := by
          intro hsurj'
          apply hns
          intro c
          obtain ⟨v, hv⟩ := hsurj' (-c)
          have hfn : (fun y ↦ MvPolynomial.eval y (-h')) =
              -(fun y ↦ MvPolynomial.eval y h') := funext fun y ↦ map_neg _ _
          rw [hfn, fderiv_neg, FunLike.coe_neg, Pi.neg_apply] at hv
          exact ⟨v, by linarith⟩
        exact hε₀_good (Or.inl (Or.inr ⟨z, hns', by dsimp only; rw [map_neg, hz, neg_neg]⟩))
      · simp only [sVal, ↓reduceIte] at hz
        exact hε₀_good (Or.inl (Or.inl ⟨z, hns, hz⟩))
    obtain ⟨v, hv⟩ := hsurj 1
    by_contra hall; push Not at hall
    have hv0 : fderiv ℝ (fun y ↦ MvPolynomial.eval y h') z v = 0 := by
      have hv_sum : v = ∑ j : Fin (d + 1), v j • Pi.single j (1 : ℝ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv_sum, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [map_smul, fderiv_mvPolynomial_eval_single, hall j, smul_zero]
    rw [hv0] at hv; exact zero_ne_one hv
  -- Degree of `G s j := resF j (sVal s) * resD j (sVal s)` is at most `Δ * r + Δ ^ 2`.
  let G (s : Bool) (j : Fin (d + 1)) : MvPolynomial (Fin d) ℝ :=
    resF j (sVal s) * resD j (sVal s)
  have hG_ne : ∀ s j, G s j ≠ 0 := fun s j ↦
    mul_ne_zero (hres_nz s j).1 (hres_nz s j).2
  have hG_deg : ∀ s j, (G s j).totalDegree ≤ Δ * r + Δ ^ 2 := by
    intro s j
    have h1 : (resF j (sVal s)).totalDegree ≤ k * r := by
      refine totalDegree_resultant_le _ _ (fun t ↦ ?_) (fun t ↦ ?_)
      · exact (totalDegree_coeff_finSuccEquiv_le _ t).trans (Nat.sub_le_sub_right
          ((MvPolynomial.totalDegree_sub _ _).trans (max_le (hhj_deg j) (by simp))) t)
      · exact (totalDegree_coeff_finSuccEquiv_le _ t).trans (Nat.sub_le_sub_right (hfj_deg j) t)
    have h2 : (resD j (sVal s)).totalDegree ≤ k * (k - 1) := by
      refine totalDegree_resultant_le _ _ (fun t ↦ ?_) (fun t ↦ ?_)
      · exact (totalDegree_coeff_finSuccEquiv_le _ t).trans (Nat.sub_le_sub_right
          ((MvPolynomial.totalDegree_sub _ _).trans (max_le (hhj_deg j) (by simp))) t)
      · dsimp only [dhUni]
        rw [derivative_finSuccEquiv]
        refine (totalDegree_coeff_finSuccEquiv_le _ t).trans (Nat.sub_le_sub_right ?_ t)
        have hpd_deg : (MvPolynomial.pderiv 0 (hj j)).totalDegree ≤ k - 1 := by
          rw [MvPolynomial.totalDegree]
          refine Finset.sup_le fun α hα ↦ ?_
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hα
          have hmem : α + Finsupp.single 0 1 ∈ (hj j).support := by
            rw [MvPolynomial.mem_support_iff]
            intro h0; rw [h0, zero_mul] at hα; exact hα rfl
          have hdeg := (MvPolynomial.le_totalDegree hmem).trans (hhj_deg j)
          have hadd : (α + Finsupp.single (0 : Fin (d + 1)) 1).sum (fun _ e ↦ e) =
              α.sum (fun _ e ↦ e) + 1 := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
            have h1 : ∀ i : Fin (d + 1),
                (α + Finsupp.single (0 : Fin (d + 1)) 1 : Fin (d + 1) →₀ ℕ) i =
                α i + (Finsupp.single (0 : Fin (d + 1)) 1) i := fun i ↦ Finsupp.add_apply _ _ _
            simp_rw [h1, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single (0 : Fin (d + 1))]
            · simp
            · intro i _ hi0; simp [Finsupp.single_eq_of_ne hi0]
            · intro h; exact (h (Finset.mem_univ _)).elim
          omega
        exact hpd_deg
    have hkr : k * r ≤ Δ * r := Nat.mul_le_mul_right r hh_deg
    have hkk : k * (k - 1) ≤ Δ ^ 2 := by
      calc k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
        _ ≤ Δ * Δ := Nat.mul_le_mul hh_deg hh_deg
        _ = Δ ^ 2 := (sq Δ).symm
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (h1.trans hkr) (h2.trans hkk))
  -- Step 4: for each `(s, j)` and each connected component `U` of `(polyZeroSet (G s j))ᶜ`,
  -- `TauCeti.nonempty_delineation` gives `≤ k ≤ Δ` continuous root sheets over `U`, each staying
  -- inside `(polyZeroSet f')ᶜ` (so hitting at most ONE component of `(polyZeroSet f')ᶜ`)!
  let unswap (j : Fin (d + 1)) (w : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ := w ∘ swapj j
  have hunswap_cont : ∀ j, Continuous (unswap j) := fun j ↦
    continuous_pi fun i ↦ continuous_apply (swapj j i)
  have hunswap_eval_f : ∀ j w, MvPolynomial.eval (unswap j w) f' = MvPolynomial.eval w (fj j) :=
    fun j w ↦ (MvPolynomial.eval_rename (swapj j) w f').symm
  have hunswap_eval_h : ∀ j w, MvPolynomial.eval (unswap j w) h' = MvPolynomial.eval w (hj j) :=
    fun j w ↦ (MvPolynomial.eval_rename (swapj j) w h').symm
  -- Delineation on any connected component `U` of `(polyZeroSet (G s j))ᶜ`.
  have hdelin : ∀ (s : Bool) (j : Fin (d + 1)) (U : Set (Fin d → ℝ)),
      U ∈ (fun y ↦ connectedComponentIn (polyZeroSet (G s j))ᶜ y) '' (polyZeroSet (G s j))ᶜ →
      ∃ (cnt : ℕ) (ρ : Fin cnt → U → ℝ),
        cnt ≤ Δ ∧
        (∀ t : Fin cnt, Continuous (ρ t)) ∧
        (∀ (y : U) (r0 : ℝ),
          MvPolynomial.eval (unswap j (Fin.cons r0 y.1)) h' = sVal s →
            ∃ t : Fin cnt, ρ t y = r0) ∧
        (∀ (t : Fin cnt) (y : U),
          unswap j (Fin.cons (ρ t y) y.1) ∈ (polyZeroSet f')ᶜ) := by
    intro s j U hU
    obtain ⟨u₀, hu₀, rfl⟩ := hU
    have : PreconnectedSpace (connectedComponentIn (polyZeroSet (G s j))ᶜ u₀) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
    let P_u : Unit → (connectedComponentIn (polyZeroSet (G s j))ᶜ u₀) → Polynomial ℝ :=
      fun _ y ↦ (hUni j (sVal s)).map (MvPolynomial.eval y.1)
    have hPu_deg : ∀ y, (P_u () y).natDegree = k := fun y ↦ by
      apply le_antisymm
      · exact Polynomial.natDegree_map_le.trans (hhUni_deg j (sVal s))
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [Polynomial.coeff_map, hhUni_lc j (sVal s), MvPolynomial.eval_C]
        exact hhj_lc_ne j
    have hPu_ne : ∀ y, P_u () y ≠ 0 := fun y h0 ↦ by
      have := hPu_deg y; rw [h0, Polynomial.natDegree_zero] at this; omega
    have hPu_sep : ∀ y, ((P_u () y).aroots ℂ).toFinset.card = k := by
      intro y
      have hyG : MvPolynomial.eval y.1 (G s j) ≠ 0 := connectedComponentIn_subset _ _ y.2
      have hyD : MvPolynomial.eval y.1 (resD j (sVal s)) ≠ 0 :=
        (mul_ne_zero_iff.mp (by simpa [G, map_mul] using hyG)).2
      have hresD_ne : Polynomial.resultant (P_u () y) (P_u () y).derivative k (k - 1) ≠ 0 := by
        have hdh : (dhUni j).map (MvPolynomial.eval y.1) = (P_u () y).derivative := by
          simp [dhUni, P_u, hUni, Polynomial.derivative_map, Polynomial.map_sub, finSuccEquiv_C_eq]
        rw [← hdh]
        dsimp only [P_u]
        have hmap := Polynomial.resultant_map_map (MvPolynomial.eval y.1)
          (f := hUni j (sVal s)) (g := dhUni j) (m := k) (n := k - 1)
        rw [hmap]
        exact hyD
      have hderiv_deg : (P_u () y).derivative.natDegree = k - 1 := by
        apply le_antisymm
        · exact (Polynomial.natDegree_derivative_le _).trans (by rw [hPu_deg y])
        · refine Polynomial.le_natDegree_of_ne_zero ?_
          rw [Polynomial.coeff_derivative, show k - 1 + 1 = k by omega,
            Polynomial.coeff_map, hhUni_lc j (sVal s), MvPolynomial.eval_C]
          exact mul_ne_zero (hhj_lc_ne j) (by positivity)
      have hcop : IsCoprime (P_u () y) (P_u () y).derivative := by
        by_contra hnc
        have h0 := (Polynomial.resultant_eq_zero_iff).mpr ⟨Or.inl (hPu_ne y), hnc⟩
        rw [hPu_deg y, hderiv_deg] at h0
        exact hresD_ne h0
      have hsep : (P_u () y).Separable := hcop
      have hsepC : ((P_u () y).map (algebraMap ℝ ℂ)).Separable := hsep.map
      have hnodup : ((P_u () y).aroots ℂ).Nodup :=
        Polynomial.nodup_roots hsepC
      rw [Multiset.toFinset_card_of_nodup hnodup]
      have hsplit := IsAlgClosed.splits ((P_u () y).map (algebraMap ℝ ℂ))
      rw [Polynomial.aroots_def, Polynomial.Splits.natDegree_eq_card_roots hsplit |>.symm,
        Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hPu_deg y]
    have hcoeff_cont : ∀ (_ : Unit) (t : ℕ),
        Continuous fun y : connectedComponentIn (polyZeroSet (G s j))ᶜ u₀ ↦
          (P_u () y).coeff t := fun _ t ↦ by
      simp_rw [P_u, Polynomial.coeff_map]
      exact (MvPolynomial.continuous_eval _).comp continuous_subtype_val
    obtain ⟨D_del⟩ := TauCeti.nonempty_delineation hcoeff_cont
      (fun _ ↦ Or.inr hPu_ne)
      (fun _ y₁ y₂ ↦ (hPu_deg y₁).trans (hPu_deg y₂).symm)
      (fun _ y₁ y₂ ↦ (hPu_sep y₁).trans (hPu_sep y₂).symm)
      (fun a b hab ↦ (hab (Subsingleton.elim a b)).elim)
    have hcnt_le : D_del.count ≤ Δ := by
      let y₀ : connectedComponentIn (polyZeroSet (G s j))ᶜ u₀ :=
        ⟨u₀, mem_connectedComponentIn hu₀⟩
      have hsub : (Finset.univ.image fun t : Fin D_del.count ↦ D_del.root t y₀) ⊆
          (P_u () y₀).roots.toFinset := by
        intro r0 hr0
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr0
        have hmem := D_del.range_root y₀
        have : D_del.root t y₀ ∈ Set.range (fun i ↦ D_del.root i y₀) := ⟨t, rfl⟩
        rw [hmem] at this
        obtain ⟨_, hne, hrt⟩ := this
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hrt)
      calc D_del.count = (Finset.univ.image fun t : Fin D_del.count ↦ D_del.root t y₀).card := by
            rw [Finset.card_image_of_injective _ (D_del.strictMono_root y₀).injective,
              Finset.card_univ, Fintype.card_fin]
        _ ≤ (P_u () y₀).roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ (P_u () y₀).roots.card := Multiset.toFinset_card_le _
        _ ≤ (P_u () y₀).natDegree := Polynomial.card_roots' _
        _ = k := hPu_deg y₀
        _ ≤ Δ := hh_deg
    refine ⟨D_del.count, D_del.root, hcnt_le, D_del.continuous_root, ?_, ?_⟩
    · intro y r0 hr0
      have hrt : (P_u () y).IsRoot r0 := by
        dsimp only [P_u, Polynomial.IsRoot]
        rw [← MvPolynomial.eval_eq_eval_mv_eval' y.1 r0]
        have := hunswap_eval_h j (Fin.cons r0 y.1)
        simp [this.symm, hr0]
      obtain ⟨t, ht, _⟩ := (D_del.isRoot_iff (k := ()) (hPu_ne y) r0).mp hrt
      exact ⟨t, ht⟩
    · intro t y hf0
      -- `ρ t y` is a root of `P_u () y`, and `hf0` says it is also a root of `(fUni j).map (eval
      -- y.1)`,
      -- contradicting `resF j (sVal s) ≠ 0` at `y.1`!
      have hrt_h : (P_u () y).IsRoot (D_del.root t y) := by
        have hmem : D_del.root t y ∈ Set.range (fun i ↦ D_del.root i y) := ⟨t, rfl⟩
        rw [D_del.range_root y] at hmem
        obtain ⟨_, _, hrt⟩ := hmem
        exact hrt
      have hrt_f : ((fUni j).map (MvPolynomial.eval y.1)).IsRoot (D_del.root t y) := by
        dsimp only [Polynomial.IsRoot]
        rw [← MvPolynomial.eval_eq_eval_mv_eval' y.1 (D_del.root t y)]
        rw [← hunswap_eval_f]
        exact hf0
      have hGnz : MvPolynomial.eval y.1 (G s j) ≠ 0 := connectedComponentIn_subset _ _ y.2
      have hhy : MvPolynomial.eval y.1 (resF j (sVal s)) ≠ 0 :=
        (mul_ne_zero_iff.mp (by simpa [G, map_mul] using hGnz)).1
      have hres_ne : Polynomial.resultant (P_u () y)
          ((fUni j).map (MvPolynomial.eval y.1)) k r ≠ 0 := by
        simpa [resF, P_u, Polynomial.resultant_map_map] using hhy
      have hqf_deg : ((fUni j).map (MvPolynomial.eval y.1)).natDegree ≤ r :=
        Polynomial.natDegree_map_le.trans ((natDegree_finSuccEquiv_le _).trans (hfj_deg j))
      have hadd := Polynomial.resultant_add_right_deg (f := P_u () y)
        (g := (fUni j).map (MvPolynomial.eval y.1)) (m := k)
        (n := ((fUni j).map (MvPolynomial.eval y.1)).natDegree)
        (r - ((fUni j).map (MvPolynomial.eval y.1)).natDegree) le_rfl
      rw [Nat.add_sub_cancel' hqf_deg] at hadd
      have hres_nat_ne : Polynomial.resultant (P_u () y)
          ((fUni j).map (MvPolynomial.eval y.1)) (P_u () y).natDegree
          ((fUni j).map (MvPolynomial.eval y.1)).natDegree ≠ 0 := by
        rw [hPu_deg y]
        intro h0; rw [h0, mul_zero] at hadd; exact hres_ne hadd
      have hcop : IsCoprime (P_u () y) ((fUni j).map (MvPolynomial.eval y.1)) := by
        by_contra hnc
        exact hres_nat_ne ((Polynomial.resultant_eq_zero_iff).mpr ⟨Or.inl (hPu_ne y), hnc⟩)
      obtain ⟨p₁, p₂, hp12⟩ := hcop
      have hev1 := congrArg (Polynomial.eval (D_del.root t y)) hp12
      simp [hrt_h.eq_zero, hrt_f.eq_zero] at hev1
  -- Step 5: for every `x' ∈ X'`, IVT gives `s : Bool` and `y ∈ C_{x'}` with `eval y h' = sVal s`,
  -- regularity gives `j` with `∂_j h'(y) ≠ 0`, 1D IVT gives a nonempty open box in `ℝ^d` of root
  -- projections inside `C_{x'}`, which meets some component `U` of `(polyZeroSet (G s j))ᶜ` and
  -- thus contains a whole continuous sheet `S_{s, j, U, t}`!
  have hcomp_list : ∀ s j,
      ((fun y ↦ connectedComponentIn (polyZeroSet (G s j))ᶜ y) '' (polyZeroSet (G s j))ᶜ).Finite :=
    fun s j ↦ (ncard_components_compl_polyZeroSet_le (G s j) (hG_deg s j)).1
  have hcomp_card : ∀ s j, (hcomp_list s j).toFinset.card ≤ (2 * (Δ * r + Δ ^ 2) + 1) ^ d := by
    intro s j
    rw [← Set.ncard_eq_toFinset_card _ (hcomp_list s j)]
    exact (ncard_components_compl_polyZeroSet_le (G s j) (hG_deg s j)).2
  choose cnt ρ hcnt_le hρ_cont hρ_cov hρ_nz using
    fun (s : Bool) (j : Fin (d + 1)) (U : (hcomp_list s j).toFinset) ↦
      hdelin s j U.1 ((hcomp_list s j).mem_toFinset.mp U.2)
  -- Each tuple `(s, j, U, t)` maps its sheet into a SINGLE connected component of `(polyZeroSet
  -- f')ᶜ`!
  have hhit : ∀ x' ∈ X', ∃ (s : Bool) (j : Fin (d + 1)) (U : (hcomp_list s j).toFinset)
      (t : Fin (cnt s j U)),
      ∃ y : U.1, unswap j (Fin.cons (ρ s j U t y) y.1) ∈
        connectedComponentIn (polyZeroSet f')ᶜ x' := by
    intro x' hx'
    let C := connectedComponentIn (polyZeroSet f')ᶜ x'
    obtain ⟨⟨a, haC, ha0⟩, _⟩ := hX'_cross x' hx'
    have hbxC := hbx_C ⟨x', hx'⟩
    have hbx_ge : δ₀ ≤ |MvPolynomial.eval (bx ⟨x', hx'⟩) h'| :=
      Finset.inf'_le (fun z : X' ↦ |MvPolynomial.eval (bx z) h'|) (Finset.mem_univ _)
    have himg_pc : IsPreconnected ((fun z ↦ MvPolynomial.eval z h') '' C) :=
      isPreconnected_connectedComponentIn.image _ (MvPolynomial.continuous_eval h').continuousOn
    have ha_in : (0 : ℝ) ∈ (fun z ↦ MvPolynomial.eval z h') '' C := ⟨a, haC, ha0⟩
    have hb_in : MvPolynomial.eval (bx ⟨x', hx'⟩) h' ∈ (fun z ↦ MvPolynomial.eval z h') '' C :=
      ⟨bx ⟨x', hx'⟩, hbxC, rfl⟩
    -- Either `ε₀` or `-ε₀` lies between `0` and `eval (bx x') h'`, hence is attained at some `z ∈
    -- C`!
    have hex_sz : ∃ (s : Bool) (z : Fin (d + 1) → ℝ), z ∈ C ∧ MvPolynomial.eval z h' = sVal s := by
      rcases lt_or_gt_of_ne (hbx_nz ⟨x', hx'⟩) with hneg | hpos
      · have hle : MvPolynomial.eval (bx ⟨x', hx'⟩) h' ≤ -ε₀ := by
          rw [abs_of_neg hneg] at hbx_ge; linarith
        obtain ⟨z, hzC, hzv⟩ := himg_pc.Icc_subset hb_in ha_in ⟨hle, by linarith⟩
        exact ⟨false, z, hzC, by simpa [sVal] using hzv⟩
      · have hge : ε₀ ≤ MvPolynomial.eval (bx ⟨x', hx'⟩) h' := by
          rw [abs_of_pos hpos] at hbx_ge; linarith
        obtain ⟨z, hzC, hzv⟩ := himg_pc.Icc_subset ha_in hb_in ⟨hε₀_pos.le, hge⟩
        exact ⟨true, z, hzC, by simpa [sVal] using hzv⟩
    obtain ⟨s, z, hzC, hzv⟩ := hex_sz
    obtain ⟨j, hj_pd⟩ := hreg s z hzv
    -- Look at the 1D function `τ ↦ eval (Function.update z j τ) h' - sVal s` near `τ = z j`:
    -- its derivative at `z j` is `eval z (pderiv j h') ≠ 0`, so it takes opposite signs at
    -- `z j - η` and `z j + η` inside an open ball around `z` contained in `C`!
    have hC_open : IsOpen C :=
      isOpen_connectedComponentIn_of_isOpen
        (isClosed_eq (MvPolynomial.continuous_eval f') continuous_const).isOpen_compl x'
    obtain ⟨η₁, hη₁, hballC⟩ := Metric.isOpen_iff.mp hC_open z hzC
    let ψ : ℝ → ℝ := fun τ ↦ MvPolynomial.eval (Function.update z j τ) h' - sVal s
    have hψ0 : ψ (z j) = 0 := by simp [ψ, Function.update_eq_self, hzv]
    have hψ_deriv : HasDerivAt ψ (MvPolynomial.eval z (MvPolynomial.pderiv j h')) (z j) :=
      (hasDerivAt_eval_update h' z j).sub_const (sVal s)
    -- Choose `0 < η < η₁ / 2` such that `ψ (z j - η)` and `ψ (z j + η)` have opposite strict signs!
    have hex_η : ∃ η : ℝ, 0 < η ∧ η < η₁ / 2 ∧
        ψ (z j - η) * ψ (z j + η) < 0 := by
      have hlim := hψ_deriv.tendsto_slope_zero
      let L := MvPolynomial.eval z (MvPolynomial.pderiv j h')
      have hLpos : 0 < |L| / 2 := half_pos (abs_pos.mpr hj_pd)
      obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim (|L| / 2) hLpos
      let η : ℝ := min (δ / 2) (η₁ / 4)
      have hη_pos : 0 < η := lt_min (half_pos hδ) (by linarith)
      have hη_ltδ : η < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
      have h1 := hclose (show η ∈ ({0}ᶜ : Set ℝ) from hη_pos.ne')
        (by rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]; exact hη_ltδ)
      have h2 := hclose (show -η ∈ ({0}ᶜ : Set ℝ) from (neg_ne_zero.mpr hη_pos.ne'))
        (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hη_pos]; exact hη_ltδ)
      simp only [smul_eq_mul, hψ0, sub_zero, Real.dist_eq] at h1 h2
      refine ⟨η, hη_pos, lt_of_le_of_lt (min_le_right _ _) (by linarith), ?_⟩
      have hplus : |ψ (z j + η) - η * L| < η * (|L| / 2) := by
        have h1' : |η| * |η⁻¹ * ψ (z j + η) - L| < |η| * (|L| / 2) := by
          rw [abs_of_pos hη_pos]; exact mul_lt_mul_of_pos_left h1 hη_pos
        rw [← abs_mul, mul_sub, ← mul_assoc, mul_inv_cancel₀ hη_pos.ne', one_mul,
          abs_of_pos hη_pos] at h1'
        exact h1'
      have hminus : |ψ (z j - η) + η * L| < η * (|L| / 2) := by
        have h2' : |η| * |(-η)⁻¹ * ψ (z j + -η) - L| < |η| * (|L| / 2) := by
          rw [abs_of_pos hη_pos]; exact mul_lt_mul_of_pos_left h2 hη_pos
        rw [← abs_mul, mul_sub, show η * ((-η)⁻¹ * ψ (z j + -η)) = -ψ (z j - η) by
          have hne : η ≠ 0 := hη_pos.ne'
          rw [sub_eq_add_neg, inv_neg, neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hne,
            one_mul],
          show -ψ (z j - η) - η * L = -(ψ (z j - η) + η * L) by ring, abs_neg,
          abs_of_pos hη_pos] at h2'
        exact h2'
      rcases lt_or_gt_of_ne hj_pd with hLn | hLp
      · have hLn' : L < 0 := hLn
        rw [abs_of_neg hLn'] at hplus hminus
        have ha1 : ψ (z j + η) < 0 := by nlinarith [(abs_lt.mp hplus).2]
        have ha2 : 0 < ψ (z j - η) := by nlinarith [(abs_lt.mp hminus).1]
        exact mul_neg_of_pos_of_neg ha2 ha1
      · have hLp' : 0 < L := hLp
        rw [abs_of_pos hLp'] at hplus hminus
        have ha1 : 0 < ψ (z j + η) := by nlinarith [(abs_lt.mp hplus).1]
        have ha2 : ψ (z j - η) < 0 := by nlinarith [(abs_lt.mp hminus).2]
        exact mul_neg_of_neg_of_pos ha2 ha1
    obtain ⟨η, hη_pos, hη_lt, hprod_neg⟩ := hex_η
    -- By continuity of `y' ↦ eval (unswap j (Fin.cons (z j ± η) y')) h' - sVal s`, the same strict
    -- sign change holds on an open ball `B' ⊂ ℝ^d` around `y₀' = Fin.tail (unswap j z)`!
    let z_sw : Fin (d + 1) → ℝ := unswap j z
    let y₀' : Fin d → ℝ := Fin.tail z_sw
    have hswap_inv : ∀ x : Fin (d + 1), swapj j (swapj j x) = x := fun x ↦ by
      simp [swapj]
    have hz_cons : ∀ τ : ℝ, unswap j (Fin.cons τ y₀') = Function.update z j τ := by
      intro τ; ext i
      by_cases hij : i = j
      · subst hij; simp [unswap, swapj]
      · simp only [unswap, Function.comp_apply, Function.update_of_ne hij]
        have hne0 : swapj j i ≠ 0 := by
          intro h0
          have : i = swapj j 0 := by rw [← h0, hswap_inv]
          exact hij (by simpa [swapj] using this)
        obtain ⟨r', hr'⟩ := Fin.eq_succ_of_ne_zero hne0
        rw [hr', Fin.cons_succ]
        simp only [y₀', z_sw, unswap, Fin.tail, Function.comp_apply, ← hr']
        exact congrArg z (hswap_inv i)
    let φm : (Fin d → ℝ) → ℝ := fun y' ↦
      MvPolynomial.eval (unswap j (Fin.cons (z j - η) y')) h' - sVal s
    let φp : (Fin d → ℝ) → ℝ := fun y' ↦
      MvPolynomial.eval (unswap j (Fin.cons (z j + η) y')) h' - sVal s
    have hφ_cont : Continuous (fun y' ↦ φm y' * φp y') := by
      have hc1 : Continuous φm :=
        ((MvPolynomial.continuous_eval h').comp ((hunswap_cont j).comp
          (continuous_const.finCons continuous_id))).sub continuous_const
      have hc2 : Continuous φp :=
        ((MvPolynomial.continuous_eval h').comp ((hunswap_cont j).comp
          (continuous_const.finCons continuous_id))).sub continuous_const
      exact hc1.mul hc2
    have hφ_neg0 : φm y₀' * φp y₀' < 0 := by
      simpa [φm, φp, hz_cons, ψ] using hprod_neg
    have hopen_B : IsOpen ({y' : Fin d → ℝ | φm y' * φp y' < 0} ∩ Metric.ball y₀' (η₁ / 2)) :=
      (isOpen_lt hφ_cont continuous_const).inter Metric.isOpen_ball
    have hne_B : ({y' : Fin d → ℝ | φm y' * φp y' < 0} ∩ Metric.ball y₀' (η₁ / 2)).Nonempty :=
      ⟨y₀', hφ_neg0, Metric.mem_ball_self (by linarith)⟩
    obtain ⟨y', ⟨hy'_neg, hy'_ball⟩, hy'_Gnz⟩ :=
      exists_eval_ne_zero_of_isOpen (hG_ne s j) hopen_B hne_B
    -- By 1D IVT on `[z j - η, z j + η]`, there exists `r0` with `eval (unswap j (cons r0 y')) h' =
    -- sVal s`!
    let g1 : ℝ → ℝ := fun τ ↦ MvPolynomial.eval (unswap j (Fin.cons τ y')) h' - sVal s
    have hg1_cont : Continuous g1 :=
      ((MvPolynomial.continuous_eval h').comp ((hunswap_cont j).comp
        (continuous_id.finCons continuous_const))).sub continuous_const
    have hex_r0 : ∃ r0 ∈ Set.Icc (z j - η) (z j + η), g1 r0 = 0 := by
      have hle_end : z j - η ≤ z j + η := by linarith
      have hy'_neg' : φm y' * φp y' < 0 := hy'_neg
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul hy'_neg'.ne) with hmn | hmp
      · have hpp : 0 < φp y' := by nlinarith
        exact intermediate_value_Icc hle_end hg1_cont.continuousOn ⟨hmn.le, hpp.le⟩
      · have hpn : φp y' < 0 := by nlinarith
        exact intermediate_value_Icc' hle_end hg1_cont.continuousOn ⟨hpn.le, hmp.le⟩
    obtain ⟨r0, ⟨hr0_lo, hr0_hi⟩, hr0_eq⟩ := hex_r0
    -- Verify `unswap j (Fin.cons r0 y') ∈ Metric.ball z η₁ ⊆ C`!
    have hinC : unswap j (Fin.cons r0 y') ∈ C := by
      apply hballC
      rw [Metric.mem_ball, dist_pi_lt_iff hη₁]
      intro i
      by_cases hij : i = j
      · subst hij
        simp only [unswap, Function.comp_apply, swapj, Equiv.swap_apply_right, Fin.cons_zero,
          Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      · have hne0 : swapj j i ≠ 0 := by
          intro h0
          have : i = swapj j 0 := by rw [← h0, hswap_inv]
          exact hij (by simpa [swapj] using this)
        obtain ⟨r', hr'⟩ := Fin.eq_succ_of_ne_zero hne0
        have h1 : unswap j (Fin.cons r0 y') i = y' r' := by
          simp [unswap, hr']
        have h2 : z i = y₀' r' := by
          simp only [y₀', z_sw, unswap, Fin.tail, Function.comp_apply, ← hr']
          exact congrArg z (hswap_inv i).symm
        rw [h1, h2]
        have hdy := (dist_pi_lt_iff (by linarith : 0 < η₁ / 2)).mp
          (Metric.mem_ball.mp hy'_ball) r'
        linarith
    let Uset := connectedComponentIn (polyZeroSet (G s j))ᶜ y'
    have hUmem : Uset ∈ (hcomp_list s j).toFinset :=
      (hcomp_list s j).mem_toFinset.mpr ⟨y', hy'_Gnz, rfl⟩
    let U : (hcomp_list s j).toFinset := ⟨Uset, hUmem⟩
    have hy'U : y' ∈ U.1 := mem_connectedComponentIn hy'_Gnz
    obtain ⟨t, ht⟩ := hρ_cov s j U ⟨y', hy'U⟩ r0 (sub_eq_zero.mp hr0_eq)
    exact ⟨s, j, U, t, ⟨y', hy'U⟩, ht.symm ▸ hinC⟩
  -- Count `X'` by injecting `X'` into the sigma type `Σ (s : Bool) (j : Fin (d+1)) (U : ...) (t :
  -- Fin (cnt s j U))`!
  let Tag := Σ (s : Bool) (j : Fin (d + 1)) (U : (hcomp_list s j).toFinset), Fin (cnt s j U)
  choose sOf jOf UOf tOf yOf hyOf using fun x' : X' ↦ hhit x'.1 x'.2
  let tagOf : X' → Tag := fun x' ↦ ⟨sOf x', jOf x', UOf x', tOf x'⟩
  have htag_inj : Function.Injective tagOf := by
    intro x₁ x₂ heq
    -- Unpack sigma equality cleanly!
    rcases x₁ with ⟨x₁, hx₁⟩
    rcases x₂ with ⟨x₂, hx₂⟩
    by_contra hne
    have hne' : x₁ ≠ x₂ := fun h ↦ hne (Subtype.ext h)
    -- Two points on the SAME continuous sheet `y ↦ unswap j (Fin.cons (ρ s j U t y) y.1)`
    -- lie in the SAME connected component of `(polyZeroSet f')ᶜ`!
    let s := sOf ⟨x₁, hx₁⟩
    let j := jOf ⟨x₁, hx₁⟩
    let U := UOf ⟨x₁, hx₁⟩
    let t := tOf ⟨x₁, hx₁⟩
    have hsheet_same : ∀ (y₁ y₂ : U.1),
        connectedComponentIn (polyZeroSet f')ᶜ (unswap j (Fin.cons (ρ s j U t y₁) y₁.1)) =
        connectedComponentIn (polyZeroSet f')ᶜ (unswap j (Fin.cons (ρ s j U t y₂) y₂.1)) := by
      intro y₁ y₂
      obtain ⟨u₀, _, hUeq⟩ := (hcomp_list s j).mem_toFinset.mp U.2
      have hU_pc : IsPreconnected U.1 := hUeq ▸ isPreconnected_connectedComponentIn
      have : PreconnectedSpace U.1 := isPreconnected_iff_preconnectedSpace.mp hU_pc
      let φ : U.1 → (Fin (d + 1) → ℝ) := fun y ↦ unswap j (Fin.cons (ρ s j U t y) y.1)
      have hφ_cont : Continuous φ :=
        (hunswap_cont j).comp (continuous_pi fun i ↦ by
          cases i using Fin.cases with
          | zero => exact hρ_cont s j U t
          | succ k => exact (continuous_apply k).comp continuous_subtype_val)
      have hpc_img : IsPreconnected (Set.range φ) := isPreconnected_range hφ_cont
      have hsub : Set.range φ ⊆ (polyZeroSet f')ᶜ := by
        rintro _ ⟨y, rfl⟩; exact hρ_nz s j U t y
      have hmem2 : φ y₂ ∈ connectedComponentIn (polyZeroSet f')ᶜ (φ y₁) :=
        hpc_img.subset_connectedComponentIn ⟨y₁, rfl⟩ hsub ⟨y₂, rfl⟩
      exact connectedComponentIn_eq hmem2
    -- Transfer `hyOf ⟨x₂, hx₂⟩` along `heq : tagOf ⟨x₁, hx₁⟩ = tagOf ⟨x₂, hx₂⟩`!
    have hex2 : ∃ y : U.1,
        unswap j (Fin.cons (ρ s j U t y) y.1) ∈ connectedComponentIn (polyZeroSet f')ᶜ x₂ := by
      let P : Tag → Prop := fun tag ↦
        ∃ y : tag.2.2.1.1,
          unswap tag.2.1 (Fin.cons (ρ tag.1 tag.2.1 tag.2.2.1 tag.2.2.2 y) y.1) ∈
            connectedComponentIn (polyZeroSet f')ᶜ x₂
      have h2 : P (tagOf ⟨x₂, hx₂⟩) := ⟨yOf ⟨x₂, hx₂⟩, hyOf ⟨x₂, hx₂⟩⟩
      have h1 : P (tagOf ⟨x₁, hx₁⟩) := by rw [heq]; exact h2
      exact h1
    obtain ⟨y₂, hy₂⟩ := hex2
    have h1 := connectedComponentIn_eq (hyOf ⟨x₁, hx₁⟩)
    have h2 := connectedComponentIn_eq hy₂
    have h3 := hsheet_same (yOf ⟨x₁, hx₁⟩) y₂
    exact hX'_disj x₁ hx₁ x₂ hx₂ hne' (h1.trans (h3.trans h2.symm))
  have hcard_Tag : Fintype.card Tag ≤ 2 * (d + 1) * Δ * (2 * Δ * r + 2 * Δ ^ 2 + 1) ^ d := by
    calc Fintype.card Tag
        = ∑ s : Bool, ∑ j : Fin (d + 1), ∑ U : (hcomp_list s j).toFinset, cnt s j U := by
          dsimp only [Tag]
          rw [Fintype.card_sigma]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Fintype.card_sigma]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Fintype.card_sigma]
          simp_rw [Fintype.card_fin]
      _ ≤ ∑ s : Bool, ∑ j : Fin (d + 1), ∑ _U : (hcomp_list s j).toFinset, Δ :=
          Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun U _ ↦ hcnt_le s j U
      _ = ∑ s : Bool, ∑ j : Fin (d + 1), (hcomp_list s j).toFinset.card * Δ := by
          simp [Finset.sum_const]
      _ ≤ ∑ _s : Bool, ∑ _j : Fin (d + 1), (2 * (Δ * r + Δ ^ 2) + 1) ^ d * Δ :=
          Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun j _ ↦
            Nat.mul_le_mul_right Δ (hcomp_card s j)
      _ = 2 * (d + 1) * Δ * (2 * Δ * r + 2 * Δ ^ 2 + 1) ^ d := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin,
            smul_eq_mul]
          have hlin : 2 * (Δ * r + Δ ^ 2) + 1 = 2 * Δ * r + 2 * Δ ^ 2 + 1 := by ring
          rw [hlin]; ring
  calc X.card = X'.card := hX'_card.symm
    _ = Fintype.card X' := (Fintype.card_coe X').symm
    _ ≤ Fintype.card Tag := Fintype.card_le_of_injective tagOf htag_inj
    _ ≤ 2 * (d + 1) * Δ * (2 * Δ * r + 2 * Δ ^ 2 + 1) ^ (d + 1 - 1) := hcard_Tag

/-- **Semialgebraic Crossing Bound** (`main.tex:390`): a semialgebraic set `S ⊆ ℝ^D` of
description complexity `(s, Δ)` crosses at most
`s * (2 * D * Δ * (2 * Δ * r + 2 * Δ ^ 2 + 1) ^ (D - 1))` pairwise distinct connected components of
`ℝ^D \ Z(f)` (`f.totalDegree ≤ r`). -/
theorem card_crossed_components_by_semialgebraic_le {D r s Δ : ℕ} (hD : 1 ≤ D)
    (f : MvPolynomial (Fin D) ℝ) (hf_deg : f.totalDegree ≤ r)
    {S : Set (Fin D → ℝ)} (hS : HasBoundedDescriptionComplexity s Δ S)
    (X : Finset (Fin D → ℝ))
    (hX_nz : ∀ x ∈ X, x ∈ (polyZeroSet f)ᶜ)
    (hX_disj : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      connectedComponentIn (polyZeroSet f)ᶜ x ≠ connectedComponentIn (polyZeroSet f)ᶜ y)
    (hX_cross : ∀ x ∈ X, Crosses S (connectedComponentIn (polyZeroSet f)ᶜ x)) :
    X.card ≤ s * (2 * D * Δ * (2 * Δ * r + 2 * Δ ^ 2 + 1) ^ (D - 1)) := by
  classical
  obtain ⟨p, Ψ, hp_deg, rfl⟩ := hS
  -- If `S` crosses a connected cell `C`, then `a ∈ C ∩ S` and `b ∈ C \ S` must differ in the sign
  -- of some `p j`, so by IVT `Z(p j)` crosses `C`!
  have hcover : ∀ x ∈ X, ∃ j : Fin s,
      Crosses (polyZeroSet (p j)) (connectedComponentIn (polyZeroSet f)ᶜ x) := by
    intro x hx
    let C := connectedComponentIn (polyZeroSet f)ᶜ x
    obtain ⟨⟨a, haC, haS⟩, ⟨b, hbC, hbS⟩⟩ := hX_cross x hx
    have hdiff : ∃ j : Fin s,
        SignType.sign (MvPolynomial.eval a (p j)) ≠ SignType.sign (MvPolynomial.eval b (p j)) := by
      by_contra hall; push Not at hall
      have hfun : (fun j ↦ SignType.sign (MvPolynomial.eval a (p j))) =
          (fun j ↦ SignType.sign (MvPolynomial.eval b (p j))) := funext hall
      have haS' : Ψ (fun j ↦ SignType.sign (MvPolynomial.eval a (p j))) := haS
      rw [hfun] at haS'
      exact hbS haS'
    obtain ⟨j, hj⟩ := hdiff
    refine ⟨j, ?_, ?_⟩
    · -- `(C ∩ Z(p j)).Nonempty`: if either `a` or `b` is a root we are done; else IVT!
      by_cases ha0 : MvPolynomial.eval a (p j) = 0
      · exact ⟨a, haC, ha0⟩
      · by_cases hb0 : MvPolynomial.eval b (p j) = 0
        · exact ⟨b, hbC, hb0⟩
        · have himg : IsPreconnected ((fun z ↦ MvPolynomial.eval z (p j)) '' C) :=
            isPreconnected_connectedComponentIn.image _
              (MvPolynomial.continuous_eval (p j)).continuousOn
          rcases lt_or_gt_of_ne ha0 with han | hap <;> rcases lt_or_gt_of_ne hb0 with hbn | hbp
          · exact (hj (by rw [sign_neg han, sign_neg hbn])).elim
          · obtain ⟨z, hzC, hz0⟩ := himg.Icc_subset ⟨a, haC, rfl⟩ ⟨b, hbC, rfl⟩ ⟨han.le, hbp.le⟩
            exact ⟨z, hzC, hz0⟩
          · obtain ⟨z, hzC, hz0⟩ := himg.Icc_subset ⟨b, hbC, rfl⟩ ⟨a, haC, rfl⟩ ⟨hbn.le, hap.le⟩
            exact ⟨z, hzC, hz0⟩
          · exact (hj (by rw [sign_pos hap, sign_pos hbp])).elim
    · -- `(C \ Z(p j)).Nonempty`: `a` and `b` have different signs, so at least one is nonzero!
      by_cases ha0 : MvPolynomial.eval a (p j) = 0
      · refine ⟨b, hbC, fun hb0 ↦ hj ?_⟩
        have hb0' : MvPolynomial.eval b (p j) = 0 := hb0
        rw [ha0, hb0']
      · exact ⟨a, haC, ha0⟩
  have hsub : X ⊆ (Finset.univ : Finset (Fin s)).biUnion fun j ↦
      X.filter fun x ↦ Crosses (polyZeroSet (p j)) (connectedComponentIn (polyZeroSet f)ᶜ x) := by
    intro x hx
    obtain ⟨j, hj⟩ := hcover x hx
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hx, hj⟩⟩
  calc X.card
      ≤ ∑ j : Fin s, (X.filter fun x ↦
          Crosses (polyZeroSet (p j)) (connectedComponentIn (polyZeroSet f)ᶜ x)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin s, 2 * D * Δ * (2 * Δ * r + 2 * Δ ^ 2 + 1) ^ (D - 1) :=
        Finset.sum_le_sum fun j _ ↦ card_crossed_components_by_polyZeroSet_le hD f hf_deg (p j)
          (hp_deg j) _ (fun x hx ↦ hX_nz x (Finset.mem_filter.mp hx).1)
          (fun x hx y hy hne ↦
            hX_disj x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne)
          (fun x hx ↦ (Finset.mem_filter.mp hx).2)
    _ = s * (2 * D * Δ * (2 * Δ * r + 2 * Δ ^ 2 + 1) ^ (D - 1)) := by simp

end SolymosiTao

end

end Papers.arxiv_2504_05861
