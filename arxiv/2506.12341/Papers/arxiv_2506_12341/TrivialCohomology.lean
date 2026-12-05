module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge A. Guccione, Juan J. Guccione,
   Christian Valqui, "Cohomology of linear cycle sets when the adjoint group is finite abelian",
   arXiv:2506.12341, https://arxiv.org/abs/2506.12341, DOI:
   https://doi.org/10.1016/j.jalgebra.2026.05.001. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12341.CohomologyComputation
public import Papers.arxiv_2506_12341.TrivialActionChar

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Explicit Cohomology and Cocycle Formula for Trivial Left Braces

Specialization of the cohomology operators $T_1, T_2, T_3, S$, the explicit cocycle formula for
$f$, and the $\Yleft = 0$ (socle) case when $H$ is a trivial finite left brace presented additively
by $e_{\mathrm{add}} : (\prod_{i : \mathrm{Fin}\,n} \mathbb{Z}/d_i\mathbb{Z}) \simeq_+ H$ with
$d_i \ge 2$.

## Main declarations

- `trivialMulEquiv`, `mulBasis_trivialMulEquiv`: canonical multiplicative presentation
  $(\prod_i \mathrm{Multiplicative}(\mathbb{Z}/d_i\mathbb{Z})) \simeq_* H$ for trivial $H$.
- `stdSymmCocycleOn_addBasis_nsmul_eq_zero`, `stdSymmCocycleOn_addBasis_pred_nsmul`,
  `stdSymmCocycleOn_disjoint_support_eq_zero`, `trivial_cocycle_apply_sum_nsmul`,
  `trivial_cocycle_d_nsmul_addBasis`: Remark `\label{alpha, etc}`.
- `cohomT1_trivial_apply`, `cohomT2_trivial_apply`, `cohomT3_trivial_apply`,
  `cohomS_trivial_apply_fst`, `cohomS_trivial_apply_snd`: Remark
  `\label{T_1, T2, T3 y S cuando H es trivial}`.
- `cohomSTrivialPaperRaw`, `exists_counterexample_cohomSTrivialPaperRaw_not_mem_ker`:
  counterexample to the printed $B_i \circ A_i t_j$ term in line 1380.
- `tailEndProd`, `trivial_cocycle_formula`, `trivial_cocycle_indep_gamma`:
  Theorem `\label{formula para f}` and independence of $f$ from $(\gamma_i)$.
- `isTrivialActionEndos_zero_iff`, `cohomT1_trivial_socle_apply`, `cohomT2_trivial_socle_apply`,
  `cohomT3_trivial_socle_apply`, `cohomS_trivial_socle_apply`, `trivial_socle_cocycle_formula`:
  $\Yleft = 0$ specializations in Section 3.3.
- `exists_nontrivial_trivial_cocycle_formula`: positive non-vacuity witness with $A \ne 1$,
  $B \ne 0$, and nontrivial $B$-terms in `trivial_cocycle_formula`.

## Source correspondence

From `Coh_Linear_Cycle_Sets_Adjoint_Group_Finite_Abelian_21-09-25.tex`, Sections 3.1–3.3
(lines 1362–1486):
- Remark (`\label{alpha, etc}`, lines 1362–1367): `trivial_cocycle_apply_sum_nsmul`,
  `trivial_cocycle_d_nsmul_addBasis`.
- Remark (`\label{T_1, T2, T3 y S cuando H es trivial}`, lines 1369–1383):
  `cohomT1_trivial_apply`, `cohomT2_trivial_apply`, `cohomT3_trivial_apply`,
  `cohomS_trivial_apply_fst`, `cohomS_trivial_apply_snd`.
- Theorem (`\label{formula para f}`, lines 1391–1461): `tailEndProd`, `trivial_cocycle_formula`,
  `trivial_cocycle_indep_gamma`.
- Section 3.3 preamble (`\label{zazaza1}`, lines 1465–1486): `isTrivialActionEndos_zero_iff`,
  `cohomT1_trivial_socle_apply`, `cohomT2_trivial_socle_apply`, `cohomT3_trivial_socle_apply`,
  `cohomS_trivial_socle_apply`, `trivial_socle_cocycle_formula`.

## Formalization Notes

- **Line 1380** (propagating Erratum 1 from lines 509 and 1186): the displayed formula for $S$ in
  Remark `\label{T_1, T2, T3 y S cuando H es trivial}` prints $A_j t_i - t_i + B_i \circ A_i t_j$
  instead of $A_j t_i - t_i + B_i \circ A_j t_j$. Here `cohomS_trivial_apply_snd` proves the true
  formula $A_j t_i - t_i + B_i(A_j t_j)$, while `cohomSTrivialPaperRaw` and
  `exists_counterexample_cohomSTrivialPaperRaw_not_mem_ker` exhibit a nontrivial trivial left brace
  action where the printed formula disagrees with $S$ and fails to lie in
  $\ker T_1 \cap \ker T_2 \cap \ker T_3$.
-/

public section

open YangBaxter.CycleSet (sigma)

namespace Papers.arxiv_2506_12341

section TrivialPresentation

variable {n : ℕ} {d : Fin n → ℕ} {H : Type*} [LeftBrace H]

/-- Canonical multiplicative presentation
$(\prod_{i : \mathrm{Fin}\,n} \mathrm{Multiplicative}(\mathbb{Z}/d_i\mathbb{Z})) \simeq_* H$
induced by an additive presentation `eAdd` when $H$ is a trivial left brace. -/
def trivialMulEquiv (hTriv : LeftBrace.IsTrivial H) (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) :
    (∀ i : Fin n, Multiplicative (ZMod (d i))) ≃* H where
  toFun x := eAdd (fun i ↦ Multiplicative.toAdd (x i))
  invFun h i := Multiplicative.ofAdd (eAdd.symm h i)
  left_inv x := funext fun i ↦ by
    change Multiplicative.ofAdd (eAdd.symm (eAdd (fun j ↦ Multiplicative.toAdd (x j))) i) = x i
    rw [eAdd.symm_apply_apply]; rfl
  right_inv h := eAdd.apply_symm_apply h
  map_mul' _ _ := by rw [LeftBrace.isTrivial_iff.mp hTriv, ← map_add]; rfl

/-- Definitional equality for `trivialMulEquiv`. -/
theorem trivialMulEquiv_def (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) :
    (trivialMulEquiv hTriv eAdd : (∀ i : Fin n, Multiplicative (ZMod (d i))) → H) =
      fun x ↦ eAdd (fun i ↦ Multiplicative.toAdd (x i)) := by rfl

@[simp, grind =]
theorem trivialMulEquiv_apply (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (x : ∀ i : Fin n, Multiplicative (ZMod (d i))) :
    trivialMulEquiv hTriv eAdd x = eAdd (fun i ↦ Multiplicative.toAdd (x i)) := by rfl

@[simp, grind =]
theorem trivialMulEquiv_symm_apply (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (h : H) (i : Fin n) :
    (trivialMulEquiv hTriv eAdd).symm h i = Multiplicative.ofAdd (eAdd.symm h i) := by rfl

/-- Under `trivialMulEquiv`, the $j$-th multiplicative generator coincides with the $j$-th additive
generator `addBasis eAdd j`. -/
theorem mulBasis_trivialMulEquiv (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (j : Fin n) :
    mulBasis (trivialMulEquiv hTriv eAdd) j = addBasis eAdd j := by
  rw [mulBasis_apply, trivialMulEquiv_apply, addBasis_apply]
  congr 1

private lemma sigma_eq_of_isTrivial (hTriv : LeftBrace.IsTrivial H) (a b : H) :
    sigma a b = b :=
  (LeftBrace.isTrivial_iff_forall_sigma_eq H).mp hTriv a b

private lemma sigma_symm_eq_of_isTrivial (hTriv : LeftBrace.IsTrivial H) (a b : H) :
    (sigma a).symm b = b :=
  (sigma a).symm_apply_eq.mpr (sigma_eq_of_isTrivial hTriv a b).symm

private lemma pow_eq_nsmul_of_isTrivial (hTriv : LeftBrace.IsTrivial H) (h : H) (k : ℕ) :
    h ^ k = k • h := by
  induction k with
  | zero => rw [pow_zero, zero_smul, LeftBrace.one_eq_zero]
  | succ k ih => rw [pow_succ, LeftBrace.isTrivial_iff.mp hTriv, ih, succ_nsmul]

private lemma mulShift_eq_nsmul_of_isTrivial (hTriv : LeftBrace.IsTrivial H) (h : H) (ℓ : ℕ) :
    mulShift h ℓ = ℓ • h := by
  rw [mulShift_apply, pow_eq_nsmul_of_isTrivial hTriv, succ_nsmul, add_sub_cancel_right]

private lemma segProd_eq_sum_of_isTrivial (hTriv : LeftBrace.IsTrivial H) (g : ℕ → H) (a b : ℕ) :
    segProd g a b = ∑ j ∈ Finset.Ico a b, g j := by
  induction b with
  | zero =>
    rw [segProd_of_le g (Nat.zero_le a), LeftBrace.one_eq_zero,
      Finset.Ico_eq_empty_of_le (Nat.zero_le a), Finset.sum_empty]
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [segProd_succ_right g hab, LeftBrace.isTrivial_iff.mp hTriv, ih,
        Finset.sum_Ico_succ_top hab]
    · have hle : b + 1 ≤ a := by omega
      rw [segProd_of_le g hle, LeftBrace.one_eq_zero, Finset.Ico_eq_empty_of_le hle,
        Finset.sum_empty]

private lemma nsmul_addBasis_eq (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (k : ℕ) (i : Fin n) :
    k • addBasis eAdd i = eAdd (Pi.single i (k : ZMod (d i))) := by
  apply eAdd.symm.injective
  rw [addBasis_apply, map_nsmul, eAdd.symm_apply_apply, eAdd.symm_apply_apply]
  ext j; by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private lemma eAdd_symm_sum_nsmul_addBasis (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (s : Finset (Fin n)) (c : Fin n → ℕ) (r : Fin n) :
    eAdd.symm (∑ i ∈ s, c i • addBasis eAdd i) r = if r ∈ s then (c r : ZMod (d r)) else 0 := by
  rw [map_sum, Finset.sum_apply]
  have hterm : ∀ i : Fin n, eAdd.symm (c i • addBasis eAdd i) r =
      if r = i then (c r : ZMod (d r)) else 0 := fun i ↦ by
    rw [nsmul_addBasis_eq, eAdd.symm_apply_apply]
    by_cases hri : r = i
    · subst hri; simp
    · simp [hri]
  simp_rw [hterm]
  by_cases hrs : r ∈ s
  · rw [Finset.sum_eq_single r]
    · simp [hrs]
    · intro i _ hir; simp [hir.symm]
    · intro hr; exact absurd hrs hr
  · simp only [hrs, ↓reduceIte]
    exact Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun hri ↦ absurd (hri ▸ hi) hrs

end TrivialPresentation

section RemarkAlphaAndOperators

variable {H I : Type*} [LeftBrace H] [AddCommGroup I] {bd : H → I → I} {yl : I → H → I}
variable {n : ℕ} {d : Fin n → ℕ}

/-- Evaluation of `stdSymmCocycleOn` on `(e_i, ℓ • e_i)` vanishes for `ℓ < d i - 1`. -/
theorem stdSymmCocycleOn_addBasis_nsmul_eq_zero (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (γ : Fin n → I) (i : Fin n) {ℓ : ℕ} (hℓ : ℓ < d i - 1) :
    (stdSymmCocycleOn eAdd hd γ).1.1 (addBasis eAdd i, ℓ • addBasis eAdd i) = 0 := by
  have : NeZero (d i) := ⟨by have := hd i; omega⟩
  have h1val : (1 : ZMod (d i)).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hd i; omega)]
  have hℓval : (ℓ : ZMod (d i)).val = ℓ := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hd i; omega)]
  rw [nsmul_addBasis_eq, addBasis_apply]
  exact stdSymmCocycleOn_apply_single_of_lt eAdd hd γ i (by rw [h1val, hℓval]; omega)

/-- Evaluation of `stdSymmCocycleOn` on `(e_i, (d i - 1) • e_i)` equals `γ i`. -/
theorem stdSymmCocycleOn_addBasis_pred_nsmul (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (γ : Fin n → I) (i : Fin n) :
    (stdSymmCocycleOn eAdd hd γ).1.1 (addBasis eAdd i, (d i - 1) • addBasis eAdd i) = γ i := by
  rw [nsmul_addBasis_eq, addBasis_apply]
  exact stdSymmCocycleOn_apply_single_pred eAdd hd γ i

/-- `stdSymmCocycleOn` vanishes on pairs `(x, y)` with disjoint supports under `eAdd.symm`. -/
theorem stdSymmCocycleOn_disjoint_support_eq_zero (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (γ : Fin n → I) {x y : H}
    (hdisj : ∀ i, eAdd.symm x i = 0 ∨ eAdd.symm y i = 0) :
    (stdSymmCocycleOn eAdd hd γ).1.1 (x, y) = 0 :=
  stdSymmCocycleOn_apply_disjoint eAdd hd γ hdisj

private lemma sum_Ico_stdSymmCocycleOn_addBasis (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (γ : Fin n → I) (i : Fin n) :
    ∑ ℓ ∈ Finset.Ico 1 (d i),
      (stdSymmCocycleOn eAdd hd γ).1.1 (addBasis eAdd i, ℓ • addBasis eAdd i) = γ i := by
  have hdi : 2 ≤ d i := hd i
  rw [Finset.sum_eq_single (d i - 1)]
  · exact stdSymmCocycleOn_addBasis_pred_nsmul eAdd hd γ i
  · intro ℓ hℓ hne
    have hlt : ℓ < d i - 1 := by
      have := (Finset.mem_Ico.mp hℓ).2; omega
    exact stdSymmCocycleOn_addBasis_nsmul_eq_zero eAdd hd γ i hlt
  · intro hmem
    exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hmem

private lemma f1Induced_trivial_apply (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (γ : Fin n → I) (f11 : Fin n → Fin n → I) (j : Fin n) (l : H) :
    f1Induced eAdd hd (trivialMulEquiv hTriv eAdd) γ f11 j l =
      ∑ i : Fin n, (eAdd.symm l i).val • f11 j i := by
  rw [f1Induced_apply, quasiLinearEval_apply]
  simp_rw [sigma_eq_of_isTrivial hTriv]
  have hs2 : ∑ i : Fin n, ∑ ℓ ∈ Finset.Ico 1 (eAdd.symm l i).val,
      (stdSymmCocycleOn eAdd hd γ).1.1 (addBasis eAdd i, ℓ • addBasis eAdd i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    have : NeZero (d i) := ⟨by have := hd i; omega⟩
    have hlt : (eAdd.symm l i).val < d i := ZMod.val_lt _
    exact stdSymmCocycleOn_addBasis_nsmul_eq_zero eAdd hd γ i
      (by have := (Finset.mem_Ico.mp hℓ).2; omega)
  have hs3 : ∑ k : Fin n, (stdSymmCocycleOn eAdd hd γ).1.1
      (∑ i ∈ Finset.univ.filter (· < k), (eAdd.symm l i).val • addBasis eAdd i,
        (eAdd.symm l k).val • addBasis eAdd k) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦
      stdSymmCocycleOn_disjoint_support_eq_zero eAdd hd γ fun r ↦ ?_
    rw [eAdd_symm_sum_nsmul_addBasis, nsmul_addBasis_eq, eAdd.symm_apply_apply]
    by_cases hrk : r = k
    · left; subst hrk; simp
    · right; simp [hrk]
  rw [hs2, hs3, add_zero, add_zero]

private lemma f1Induced_trivial_nsmul_addBasis (hTriv : LeftBrace.IsTrivial H)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (γ : Fin n → I) (f11 : Fin n → Fin n → I) (j i : Fin n) {ℓ : ℕ} (hℓ : ℓ < d i) :
    f1Induced eAdd hd (trivialMulEquiv hTriv eAdd) γ f11 j (ℓ • addBasis eAdd i) =
      ℓ • f11 j i := by
  have : NeZero (d i) := ⟨by have := hd i; omega⟩
  rw [f1Induced_trivial_apply hTriv eAdd hd, nsmul_addBasis_eq, eAdd.symm_apply_apply,
    Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, ZMod.val_natCast, Nat.mod_eq_of_lt hℓ]
  · intro r _ hri; simp [hri]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma bd_pow_addBasis (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (j : Fin n) (k : ℕ) (y : I) :
    bd (addBasis eAdd j ^ k) y = (endA eAdd hAct j ^ k) y := by
  induction k with
  | zero => rw [pow_zero, LeftBrace.one_eq_zero, hAct.bd_zero_left, pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ, hAct.bd_mul, ih, pow_succ']
    rfl

private lemma bd_nsmul_addBasis (hTriv : LeftBrace.IsTrivial H)
    (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (j : Fin n) (k : ℕ) (y : I) :
    bd (k • addBasis eAdd j) y = (endA eAdd hAct j ^ k) y := by
  rw [← pow_eq_nsmul_of_isTrivial hTriv, bd_pow_addBasis hAct]

/-- Remark `\label{alpha, etc}` (first identity): when $H$ is trivial and $(\alpha_\gamma, -f)$ is
a total $2$-cocycle, $f(h, -)$ is linear on canonical basis combinations $\sum_i \lambda_i e_i$
with $0 \le \lambda_i < d_i$. -/
theorem trivial_cocycle_apply_sum_nsmul (hTriv : LeftBrace.IsTrivial H)
    (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    {γ : Fin n → I} {f : AddGroup.pointedTwoCochains H I}
    (hcoc : ((stdSymmCocycleOn eAdd hd γ).1, -f) ∈ twoCocycles hAct)
    (h : H) {lam : Fin n → ℕ} (hlam : ∀ i : Fin n, lam i < d i) :
    f.1 (h, ∑ i : Fin n, lam i • addBasis eAdd i) =
      ∑ i : Fin n, lam i • f.1 (h, addBasis eAdd i) := by
  obtain ⟨haql, _⟩ := (stdSymmCocycleOn_pair_neg_mem_twoCocycles_iff hAct eAdd hd γ f).mp hcoc
  rw [isAlphaQuasiLinear_sum_nsmul_addBasis hAct eAdd hd haql h hlam]
  simp_rw [sigma_eq_of_isTrivial hTriv]
  have hs2 : ∑ i : Fin n, ∑ ℓ ∈ Finset.Ico 1 (lam i),
      (stdSymmCocycleOn eAdd hd γ).1.1 (addBasis eAdd i, ℓ • addBasis eAdd i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun ℓ hℓ ↦
      stdSymmCocycleOn_addBasis_nsmul_eq_zero eAdd hd γ i
        (by have := (Finset.mem_Ico.mp hℓ).2; have := hlam i; omega)
  have hs3 : ∑ k : Fin n, (stdSymmCocycleOn eAdd hd γ).1.1
      (∑ i ∈ Finset.univ.filter (· < k), lam i • addBasis eAdd i, lam k • addBasis eAdd k) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦
      stdSymmCocycleOn_disjoint_support_eq_zero eAdd hd γ fun r ↦ ?_
    rw [eAdd_symm_sum_nsmul_addBasis, nsmul_addBasis_eq, eAdd.symm_apply_apply]
    by_cases hrk : r = k
    · left; subst hrk; simp
    · right; simp [hrk]
  rw [hs2, hs3, add_zero, add_zero]

/-- Remark `\label{alpha, etc}` (second identity): when $H$ is trivial and $(\alpha_\gamma, -f)$ is
a total $2$-cocycle, $d_i f(h, e_i) + \gamma_i - h \blackdiamond \gamma_i = 0$. -/
theorem trivial_cocycle_d_nsmul_addBasis (hTriv : LeftBrace.IsTrivial H)
    (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    {γ : Fin n → I} {f : AddGroup.pointedTwoCochains H I}
    (hcoc : ((stdSymmCocycleOn eAdd hd γ).1, -f) ∈ twoCocycles hAct)
    (h : H) (i : Fin n) :
    d i • f.1 (h, addBasis eAdd i) + γ i - bd h (γ i) = 0 := by
  obtain ⟨haql, _⟩ := (stdSymmCocycleOn_pair_neg_mem_twoCocycles_iff hAct eAdd hd γ f).mp hcoc
  have hrel := isAlphaQuasiLinear_d_nsmul_addBasis_eq_zero hAct eAdd hd haql h i
  simp_rw [sigma_eq_of_isTrivial hTriv] at hrel
  rwa [sum_Ico_stdSymmCocycleOn_addBasis eAdd hd γ i] at hrel

/-- Remark `\label{T_1, T2, T3 y S cuando H es trivial}` ($T_1$): explicit formula for `cohomT1` on
a trivial left brace. -/
theorem cohomT1_trivial_apply (hTriv : LeftBrace.IsTrivial H)
    (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (x : (Fin n → I) × (Fin n → Fin n → I)) (j i : Fin n) :
    cohomT1 hAct eAdd hd (trivialMulEquiv hTriv eAdd) x j i =
      d i • x.2 j i + x.1 i - endA eAdd hAct j (x.1 i) := by
  rw [cohomT1_apply, mulBasis_trivialMulEquiv]
  simp_rw [sigma_eq_of_isTrivial hTriv]
  rw [sum_Ico_stdSymmCocycleOn_addBasis eAdd hd x.1 i, endA_apply]

/-- Remark `\label{T_1, T2, T3 y S cuando H es trivial}` ($T_2$): explicit formula for `cohomT2` on
a trivial left brace. -/
theorem cohomT2_trivial_apply (hTriv : LeftBrace.IsTrivial H)
    (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (x : (Fin n → I) × (Fin n → Fin n → I)) (j i : Fin n) :
    cohomT2 hAct eAdd hd (trivialMulEquiv hTriv eAdd) x j i =
      (∑ ℓ ∈ Finset.range (d j), (endA eAdd hAct j ^ (d j - 1 - ℓ)) (x.2 j i)) +
      endB eAdd hAct i (∑ ℓ ∈ Finset.Ico 1 (d j), ℓ • (endA eAdd hAct j ^ ℓ) (x.2 j j)) -
      endB eAdd hAct i (x.1 j) := by
  rw [cohomT2_apply]
  simp_rw [sigma_eq_of_isTrivial hTriv, f1Induced_addBasis, mulBasis_trivialMulEquiv,
    mulShift_eq_nsmul_of_isTrivial hTriv]
  have hs1 : ∑ ℓ ∈ Finset.range (d j), bd (addBasis eAdd j ^ (d j - 1 - ℓ)) (x.2 j i) =
      ∑ ℓ ∈ Finset.range (d j), (endA eAdd hAct j ^ (d j - 1 - ℓ)) (x.2 j i) :=
    Finset.sum_congr rfl fun ℓ _ ↦ bd_pow_addBasis hAct eAdd j (d j - 1 - ℓ) (x.2 j i)
  have hs2 : ∑ ℓ ∈ Finset.Ico 1 (d j),
      yl (bd (addBasis eAdd j ^ ℓ)
        (f1Induced eAdd hd (trivialMulEquiv hTriv eAdd) x.1 x.2 j (ℓ • addBasis eAdd j)))
        (addBasis eAdd i) =
      endB eAdd hAct i (∑ ℓ ∈ Finset.Ico 1 (d j), ℓ • (endA eAdd hAct j ^ ℓ) (x.2 j j)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hlt : ℓ < d j := (Finset.mem_Ico.mp hℓ).2
    rw [f1Induced_trivial_nsmul_addBasis hTriv eAdd hd x.1 x.2 j j hlt,
      bd_pow_addBasis hAct eAdd j ℓ, map_nsmul, endB_apply]
  have hs3 : ∑ ℓ ∈ Finset.Ico 1 (d j),
      yl (bd (addBasis eAdd j ^ (ℓ + 1))
        ((stdSymmCocycleOn eAdd hd x.1).1.1 (addBasis eAdd j, ℓ • addBasis eAdd j)))
        (addBasis eAdd i) = endB eAdd hAct i (x.1 j) := by
    have hdj : 2 ≤ d j := hd j
    rw [Finset.sum_eq_single (d j - 1)]
    · rw [stdSymmCocycleOn_addBasis_pred_nsmul eAdd hd x.1 j,
        Nat.sub_add_cancel (by omega : 1 ≤ d j), pow_eq_nsmul_of_isTrivial hTriv,
        nsmul_addBasis_eq, ZMod.natCast_self, Pi.single_zero, map_zero, hAct.bd_zero_left,
        endB_apply]
    · intro ℓ hℓ hne
      have hlt : ℓ < d j - 1 := by have := (Finset.mem_Ico.mp hℓ).2; omega
      rw [stdSymmCocycleOn_addBasis_nsmul_eq_zero eAdd hd x.1 j hlt, hAct.bd_zero_right,
        hAct.yl_zero_left]
    · intro hmem
      exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hmem
  rw [hs1, hs2, hs3]

/-- Remark `\label{T_1, T2, T3 y S cuando H es trivial}` ($T_3$): explicit formula for `cohomT3` on
a trivial left brace. -/
theorem cohomT3_trivial_apply (hTriv : LeftBrace.IsTrivial H)
    (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (x : (Fin n → I) × (Fin n → Fin n → I)) (q : {q : Fin n × Fin n // q.1 < q.2}) (k : Fin n) :
    cohomT3 hAct eAdd hd (trivialMulEquiv hTriv eAdd) x q k =
      x.2 q.1.1 k - x.2 q.1.2 k +
        endA eAdd hAct q.1.1 (x.2 q.1.2 k) - endA eAdd hAct q.1.2 (x.2 q.1.1 k) +
        endB eAdd hAct k (endA eAdd hAct q.1.1 (x.2 q.1.2 q.1.1)) -
        endB eAdd hAct k (endA eAdd hAct q.1.2 (x.2 q.1.1 q.1.2)) := by
  have hne : q.1.1 ≠ q.1.2 := q.2.ne
  have hα_ji : (stdSymmCocycleOn eAdd hd x.1).1.1
      (addBasis eAdd q.1.2, addBasis eAdd q.1.1) = 0 :=
    stdSymmCocycleOn_disjoint_support_eq_zero eAdd hd x.1 fun r ↦ by
      rw [addBasis_apply, addBasis_apply, eAdd.symm_apply_apply, eAdd.symm_apply_apply]
      by_cases hr : r = q.1.2
      · right; subst hr; simp [hne.symm]
      · left; simp [hr]
  have hα_ij : (stdSymmCocycleOn eAdd hd x.1).1.1
      (addBasis eAdd q.1.1, addBasis eAdd q.1.2) = 0 :=
    stdSymmCocycleOn_disjoint_support_eq_zero eAdd hd x.1 fun r ↦ by
      rw [addBasis_apply, addBasis_apply, eAdd.symm_apply_apply, eAdd.symm_apply_apply]
      by_cases hr : r = q.1.1
      · right; subst hr; simp [hne]
      · left; simp [hr]
  rw [cohomT3_apply, fMagmaF_apply, fMagmaF_apply]
  simp only [fMagma_of, piY_of, mulBasis_trivialMulEquiv, sigma_eq_of_isTrivial hTriv,
    sigma_symm_eq_of_isTrivial hTriv, f1Induced_addBasis, hα_ji, hα_ij, hAct.bd_zero_right,
    hAct.yl_zero_left, sub_zero, endA_apply, endB_apply]
  abel

/-- Remark `\label{T_1, T2, T3 y S cuando H es trivial}` ($S$, first component):
`(cohomS ... t₀).1 i = d i • t₀ i`. -/
theorem cohomS_trivial_apply_fst (hTriv : LeftBrace.IsTrivial H)
    (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (t₀ : Fin n → I) (i : Fin n) :
    (cohomS hAct eAdd (trivialMulEquiv hTriv eAdd) t₀).1 i = d i • t₀ i := by
  rw [cohomS_apply_fst]

/-- Remark `\label{T_1, T2, T3 y S cuando H es trivial}` ($S$, second component, with the line 1380
typo repaired to $A_j t_j$):
`(cohomS ... t₀).2 j i = A j (t₀ i) - t₀ i + B i (A j (t₀ j))`. -/
theorem cohomS_trivial_apply_snd (hTriv : LeftBrace.IsTrivial H)
    (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (t₀ : Fin n → I) (j i : Fin n) :
    (cohomS hAct eAdd (trivialMulEquiv hTriv eAdd) t₀).2 j i =
      endA eAdd hAct j (t₀ i) - t₀ i + endB eAdd hAct i (endA eAdd hAct j (t₀ j)) := by
  rw [cohomS_apply_snd, mulBasis_trivialMulEquiv]
  simp_rw [sigma_eq_of_isTrivial hTriv]
  have h1val : ∀ r : Fin n, (1 : ZMod (d r)).val = 1 := fun r ↦ by
    have : NeZero (d r) := ⟨by have := hd r; omega⟩
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hd r; omega)]
  have hs1 : ∑ k : Fin n, (eAdd.symm (addBasis eAdd i) k).val • t₀ k = t₀ i := by
    rw [addBasis_apply, eAdd.symm_apply_apply, Finset.sum_eq_single i]
    · simp [h1val i]
    · intro k _ hki; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hs2 : ∑ k : Fin n, (eAdd.symm (addBasis eAdd j) k).val •
      yl (bd (addBasis eAdd j) (t₀ k)) (addBasis eAdd i) =
      endB eAdd hAct i (endA eAdd hAct j (t₀ j)) := by
    rw [addBasis_apply, eAdd.symm_apply_apply, Finset.sum_eq_single j]
    · simp [h1val j, endA_apply, endB_apply]
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hs1, hs2]; simp_rw [endA_apply]; abel

/-- Literal transcription of the line 1380 printed formula for $S$ in Remark
`\label{T_1, T2, T3 y S cuando H es trivial}`, carrying the erroneous $B_i(A_i t_j)$ term instead
of $B_i(A_j t_j)$. -/
def cohomSTrivialPaperRaw (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (t₀ : Fin n → I) :
    (Fin n → I) × (Fin n → Fin n → I) :=
  (fun i ↦ d i • t₀ i,
   fun j i ↦ endA eAdd hAct j (t₀ i) - t₀ i + endB eAdd hAct i (endA eAdd hAct i (t₀ j)))

/-- Definitional equality for `cohomSTrivialPaperRaw`. -/
theorem cohomSTrivialPaperRaw_def (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) :
    cohomSTrivialPaperRaw hAct eAdd = fun t₀ ↦
      (fun i ↦ d i • t₀ i,
       fun j i ↦ endA eAdd hAct j (t₀ i) - t₀ i +
         endB eAdd hAct i (endA eAdd hAct i (t₀ j))) := by rfl

@[simp, grind =]
theorem cohomSTrivialPaperRaw_apply_fst (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (t₀ : Fin n → I) (i : Fin n) :
    (cohomSTrivialPaperRaw hAct eAdd t₀).1 i = d i • t₀ i := by rfl

@[simp, grind =]
theorem cohomSTrivialPaperRaw_apply_snd (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (t₀ : Fin n → I) (j i : Fin n) :
    (cohomSTrivialPaperRaw hAct eAdd t₀).2 j i =
      endA eAdd hAct j (t₀ i) - t₀ i + endB eAdd hAct i (endA eAdd hAct i (t₀ j)) := by rfl

end RemarkAlphaAndOperators

section CocycleFormula

variable {H I : Type*} [LeftBrace H] [AddCommGroup I] {bd : H → I → I} {yl : I → H → I}
variable {n : ℕ} {d : Fin n → ℕ}

/-- Suffix endomorphism product $A_{j+1}^{k_{j+1}} \cdots A_{n-1}^{k_{n-1}}$ on `I`. -/
def tailEndProd (A : Fin n → AddMonoid.End I) (k : Fin n → ℕ) (j : Fin n) : AddMonoid.End I :=
  orderedEndProd A (fun r ↦ if j < r then k r else 0)

/-- Definitional equality for `tailEndProd`. -/
theorem tailEndProd_def (A : Fin n → AddMonoid.End I) (k : Fin n → ℕ) (j : Fin n) :
    tailEndProd A k j = orderedEndProd A (fun r ↦ if j < r then k r else 0) := by rfl

private lemma bd_sum_nsmul_addBasis (hTriv : LeftBrace.IsTrivial H)
    (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (e : Fin n → ℕ) (y : I) :
    bd (∑ i : Fin n, e i • addBasis eAdd i) y = orderedEndProd (endA eAdd hAct) e y := by
  let bdEnd : H → AddMonoid.End I := fun h ↦ AddMonoidHom.mk' (bd h) (hAct.bd_add h)
  have h0 : bdEnd 0 = 1 := by ext z; exact hAct.bd_zero_left z
  have hadd : ∀ a b : H, bdEnd (a + b) = bdEnd a * bdEnd b := fun a b ↦ by
    ext z; change bd (a + b) z = bd a (bd b z)
    rw [add_comm a b, ← LeftBrace.isTrivial_iff.mp hTriv b a, hAct.bd_mul]
  have hnsmul : ∀ (c : ℕ) (a : H), bdEnd (c • a) = bdEnd a ^ c := fun c a ↦ by
    induction c with
    | zero => simp [h0]
    | succ c ih => rw [succ_nsmul, hadd, ih, pow_succ]
  have hgen : ∀ {m : ℕ} (f : Fin m → H) (c : Fin m → ℕ),
      bdEnd (∑ i : Fin m, c i • f i) = orderedEndProd (fun i ↦ bdEnd (f i)) c := by
    intro m; induction m with
    | zero => intro f c; simp [h0]
    | succ m ih =>
      intro f c
      rw [Fin.sum_univ_succ, hadd, hnsmul, ih, orderedEndProd_succ]
  have h := congrArg (fun φ : AddMonoid.End I ↦ φ y) (hgen (addBasis eAdd) e)
  exact h

/-- Action of a suffix sum $\sum_{r > j} k_r e_r$ under $\blackdiamond$ equals `tailEndProd`. -/
theorem bd_tailSum_eq_tailEndProd (hTriv : LeftBrace.IsTrivial H)
    (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (k : Fin n → ℕ) (j : Fin n) (y : I) :
    bd (∑ r ∈ Finset.univ.filter (j < ·), k r • addBasis eAdd r) y =
      tailEndProd (endA eAdd hAct) k j y := by
  have hsum : ∑ r ∈ Finset.univ.filter (j < ·), k r • addBasis eAdd r =
      ∑ r : Fin n, (if j < r then k r else 0) • addBasis eAdd r := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> simp
  rw [hsum, bd_sum_nsmul_addBasis hTriv hAct eAdd, tailEndProd_def]

private lemma bd_tailSum_bd_nsmul (hTriv : LeftBrace.IsTrivial H)
    (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (k : Fin n → ℕ) (j : Fin n) (c : ℕ) (y : I) :
    bd (∑ r ∈ Finset.univ.filter (j < ·), k r • addBasis eAdd r)
        (bd (c • addBasis eAdd j) y) =
      (endA eAdd hAct j ^ c * tailEndProd (endA eAdd hAct) k j) y := by
  rw [← hAct.bd_mul, LeftBrace.isTrivial_iff.mp hTriv, add_comm,
    ← LeftBrace.isTrivial_iff.mp hTriv, hAct.bd_mul, bd_tailSum_eq_tailEndProd hTriv hAct,
    bd_nsmul_addBasis hTriv hAct]
  rfl

private lemma yl_sum_nsmul_addBasis (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (y : I) (lam : Fin n → ℕ) :
    yl y (∑ u : Fin n, lam u • addBasis eAdd u) =
      ∑ u : Fin n, lam u • endB eAdd hAct u y := by
  let ylR : H →+ I := AddMonoidHom.mk' (fun l ↦ yl y l) (fun l m ↦ hAct.yl_add_right y l m)
  change ylR (∑ u : Fin n, lam u • addBasis eAdd u) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun u _ ↦ map_nsmul ylR _ _

/-- Theorem `\label{formula para f}`: explicit closed-form formula for $f(\sum_j k_j e_j,
\sum_u \lambda_u e_u)$ in terms of the basis values $f(e_j, e_u)$ and the endomorphisms
$A_i, B_i$ when $H$ is a trivial left brace. -/
theorem trivial_cocycle_formula (hTriv : LeftBrace.IsTrivial H)
    (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    {γ : Fin n → I} {f : AddGroup.pointedTwoCochains H I}
    (hcoc : ((stdSymmCocycleOn eAdd hd γ).1, -f) ∈ twoCocycles hAct)
    {k lam : Fin n → ℕ} (hk : ∀ j : Fin n, k j < d j) (hlam : ∀ u : Fin n, lam u < d u) :
    f.1 (∑ j : Fin n, k j • addBasis eAdd j, ∑ u : Fin n, lam u • addBasis eAdd u) =
      (∑ j : Fin n, ∑ ℓ ∈ Finset.range (k j), ∑ u : Fin n,
        lam u • ((endA eAdd hAct j ^ (k j - ℓ - 1) * tailEndProd (endA eAdd hAct) k j)
          (f.1 (addBasis eAdd j, addBasis eAdd u)))) +
      (∑ j : Fin n, ∑ ℓ ∈ Finset.range (k j), ∑ i ∈ Finset.univ.filter (j < ·), ∑ u : Fin n,
        (k i * lam u) • (endB eAdd hAct u
          ((endA eAdd hAct j ^ (k j - ℓ - 1) * tailEndProd (endA eAdd hAct) k j)
            (f.1 (addBasis eAdd j, addBasis eAdd i))))) +
      (∑ j : Fin n, ∑ ℓ ∈ Finset.Ico 1 (k j), ∑ u : Fin n,
        (ℓ * lam u) • (endB eAdd hAct u
          ((endA eAdd hAct j ^ ℓ * tailEndProd (endA eAdd hAct) k j)
            (f.1 (addBasis eAdd j, addBasis eAdd j))))) := by
  obtain ⟨_, hhor⟩ := (stdSymmCocycleOn_pair_neg_mem_twoCocycles_iff hAct eAdd hd γ f).mp hcoc
  have hf0_left : ∀ y : H, f.1 (0, y) = 0 := fun y ↦
    (AddGroup.mem_pointedTwoCochains_iff.mp f.2 y).1
  have hf0_right : ∀ x : H, f.1 (x, 0) = 0 := fun x ↦
    (AddGroup.mem_pointedTwoCochains_iff.mp f.2 x).2
  let m : H := ∑ u : Fin n, lam u • addBasis eAdd u
  let T : Fin n → H := fun j ↦ ∑ r ∈ Finset.univ.filter (j < ·), k r • addBasis eAdd r
  let g : ℕ → H := fun j ↦ if hj : j < n then k ⟨j, hj⟩ • addBasis eAdd ⟨j, hj⟩ else 0
  have hseg_all : segProd g 0 n = ∑ j : Fin n, k j • addBasis eAdd j := by
    rw [segProd_eq_sum_of_isTrivial hTriv, Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [g, j.isLt]
  have hseg_tail : ∀ j : Fin n, segProd g (j.1 + 1) n = T j := fun j ↦ by
    rw [segProd_eq_sum_of_isTrivial hTriv]
    symm
    refine Finset.sum_nbij (fun r : Fin n ↦ r.1) ?_ ?_ ?_ ?_
    · intro r hr
      exact Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hr).2; exact this, r.isLt⟩
    · intro r₁ _ r₂ _ h; exact Fin.ext h
    · intro r hr
      rcases Finset.mem_Ico.mp hr with ⟨hjr, hrn⟩
      exact ⟨⟨r, hrn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjr⟩, rfl⟩
    · intro r _; simp [g, r.isLt]
  -- Step 1: apply horizontalCocycleCond_segProd to g
  have hstep1 : f.1 (∑ j : Fin n, k j • addBasis eAdd j, m) =
      (∑ j : Fin n, bd (T j) (f.1 (k j • addBasis eAdd j, m))) +
      (∑ j : Fin n, yl (bd (T j) (f.1 (k j • addBasis eAdd j, T j))) m) := by
    rw [← hseg_all, horizontalCocycleCond_segProd hAct hhor hf0_left g n m]
    simp_rw [sigma_eq_of_isTrivial hTriv, sigma_symm_eq_of_isTrivial hTriv]
    have h1 : ∑ j ∈ Finset.range n, bd (segProd g (j + 1) n) (f.1 (g j, m)) =
        ∑ j : Fin n, bd (T j) (f.1 (k j • addBasis eAdd j, m)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hseg_tail j]; simp [g, j.isLt]
    have h2 : ∑ j ∈ Finset.range (n - 1),
        yl (bd (segProd g (j + 1) n) (f.1 (g j, segProd g (j + 1) n))) m =
        ∑ j : Fin n, yl (bd (T j) (f.1 (k j • addBasis eAdd j, T j))) m := by
      cases n with
      | zero => simp
      | succ n' =>
        rw [Nat.add_sub_cancel]
        have hlast : yl (bd (segProd g (n' + 1) (n' + 1))
            (f.1 (g n', segProd g (n' + 1) (n' + 1)))) m = 0 := by
          rw [segProd_of_le g le_rfl, LeftBrace.one_eq_zero, hf0_right, hAct.bd_zero_right,
            hAct.yl_zero_left]
        have hsum_eq : ∑ j ∈ Finset.range n',
            yl (bd (segProd g (j + 1) (n' + 1)) (f.1 (g j, segProd g (j + 1) (n' + 1)))) m =
          ∑ j ∈ Finset.range (n' + 1),
            yl (bd (segProd g (j + 1) (n' + 1)) (f.1 (g j, segProd g (j + 1) (n' + 1)))) m := by
          rw [Finset.sum_range_succ, hlast, add_zero]
        rw [hsum_eq, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hseg_tail j]; simp [g, Nat.lt_succ_iff.mp j.isLt]
    have h3 : ∑ j ∈ Finset.range (n - 1),
        yl (bd (segProd g j n)
          ((stdSymmCocycleOn eAdd hd γ).1.1 (g j, segProd g (j + 1) n))) m = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjn : j < n := by have := Finset.mem_range.mp hj; omega
      let jf : Fin n := ⟨j, hjn⟩
      have hα0 : (stdSymmCocycleOn eAdd hd γ).1.1 (g j, segProd g (j + 1) n) = 0 := by
        have hgj : g j = k jf • addBasis eAdd jf := by simp [g, hjn, jf]
        rw [hgj, hseg_tail jf]
        refine stdSymmCocycleOn_disjoint_support_eq_zero eAdd hd γ fun r ↦ ?_
        rw [nsmul_addBasis_eq, eAdd.symm_apply_apply, eAdd_symm_sum_nsmul_addBasis]
        by_cases hrj : r = jf
        · right; subst hrj; simp
        · left; simp [hrj]
      rw [hα0, hAct.bd_zero_right, hAct.yl_zero_left]
    rw [h1, h2, h3, sub_zero]
  -- Step 2: expand f(k_j • e_j, h) via horizontalCocycleCond_pow_left
  have hpow : ∀ (j : Fin n) (h : H),
      f.1 (k j • addBasis eAdd j, h) =
        (∑ ℓ ∈ Finset.range (k j),
          bd ((k j - ℓ - 1) • addBasis eAdd j) (f.1 (addBasis eAdd j, h))) +
        (∑ ℓ ∈ Finset.Ico 1 (k j),
          yl (bd (ℓ • addBasis eAdd j) (f.1 (addBasis eAdd j, ℓ • addBasis eAdd j))) h) := by
    intro j h
    rw [← pow_eq_nsmul_of_isTrivial hTriv,
      horizontalCocycleCond_pow_left hAct hhor hf0_left (k j) (addBasis eAdd j) h]
    simp_rw [sigma_eq_of_isTrivial hTriv, mulShift_eq_nsmul_of_isTrivial hTriv,
      pow_eq_nsmul_of_isTrivial hTriv]
    have hα0 : ∑ ℓ ∈ Finset.Ico 1 (k j),
        yl (bd ((ℓ + 1) • addBasis eAdd j)
          ((stdSymmCocycleOn eAdd hd γ).1.1 (addBasis eAdd j, ℓ • addBasis eAdd j))) h = 0 :=
      Finset.sum_eq_zero fun ℓ hℓ ↦ by
        have hlt : ℓ < d j - 1 := by
          have := (Finset.mem_Ico.mp hℓ).2; have := hk j; omega
        rw [stdSymmCocycleOn_addBasis_nsmul_eq_zero eAdd hd γ j hlt, hAct.bd_zero_right,
          hAct.yl_zero_left]
    rw [hα0, sub_zero]
  -- Step 3: substitute hpow and combine via yl_bd_eq
  have hbd_sum : ∀ (h : H) {ι : Type} (s : Finset ι) (u : ι → I),
      bd h (∑ x ∈ s, u x) = ∑ x ∈ s, bd h (u x) := by
    intro h _ s u
    exact map_sum (AddMonoidHom.mk' (bd h) (hAct.bd_add h)) u s
  have hyl_sum : ∀ (h : H) {ι : Type} (s : Finset ι) (u : ι → I),
      yl (∑ x ∈ s, u x) h = ∑ x ∈ s, yl (u x) h := by
    intro h _ s u
    exact map_sum (AddMonoidHom.mk' (fun y ↦ yl y h) (fun y z ↦ hAct.yl_add_left y z h)) u s
  have hstep3 : f.1 (∑ j : Fin n, k j • addBasis eAdd j, m) =
      (∑ j : Fin n, ∑ ℓ ∈ Finset.range (k j),
        (endA eAdd hAct j ^ (k j - ℓ - 1) * tailEndProd (endA eAdd hAct) k j)
          (f.1 (addBasis eAdd j, m))) +
      (∑ j : Fin n, ∑ ℓ ∈ Finset.range (k j),
        yl ((endA eAdd hAct j ^ (k j - ℓ - 1) * tailEndProd (endA eAdd hAct) k j)
          (f.1 (addBasis eAdd j, T j))) m) +
      (∑ j : Fin n, ∑ ℓ ∈ Finset.Ico 1 (k j),
        yl ((endA eAdd hAct j ^ ℓ * tailEndProd (endA eAdd hAct) k j)
          (f.1 (addBasis eAdd j, ℓ • addBasis eAdd j))) m) := by
    rw [hstep1]
    simp_rw [hpow, hAct.bd_add, hAct.yl_add_left, hbd_sum, hyl_sum, Finset.sum_add_distrib]
    have hcomb : (∑ j : Fin n, ∑ ℓ ∈ Finset.Ico 1 (k j),
        bd (T j) (yl (bd (ℓ • addBasis eAdd j) (f.1 (addBasis eAdd j, ℓ • addBasis eAdd j))) m)) +
      (∑ j : Fin n, ∑ ℓ ∈ Finset.Ico 1 (k j),
        yl (bd (T j)
          (yl (bd (ℓ • addBasis eAdd j) (f.1 (addBasis eAdd j, ℓ • addBasis eAdd j))) (T j))) m) =
      ∑ j : Fin n, ∑ ℓ ∈ Finset.Ico 1 (k j),
        yl ((endA eAdd hAct j ^ ℓ * tailEndProd (endA eAdd hAct) k j)
          (f.1 (addBasis eAdd j, ℓ • addBasis eAdd j))) m := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hyl := hAct.yl_bd_eq (T j) m
        (bd (ℓ • addBasis eAdd j) (f.1 (addBasis eAdd j, ℓ • addBasis eAdd j)))
      rw [hTriv.lambda_apply] at hyl
      rw [← hyl, bd_tailSum_bd_nsmul hTriv hAct eAdd k j ℓ]
    have ht1 : ∑ j : Fin n, ∑ ℓ ∈ Finset.range (k j),
        bd (T j) (bd ((k j - ℓ - 1) • addBasis eAdd j) (f.1 (addBasis eAdd j, m))) =
      ∑ j : Fin n, ∑ ℓ ∈ Finset.range (k j),
        (endA eAdd hAct j ^ (k j - ℓ - 1) * tailEndProd (endA eAdd hAct) k j)
          (f.1 (addBasis eAdd j, m)) :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ℓ _ ↦
        bd_tailSum_bd_nsmul hTriv hAct eAdd k j (k j - ℓ - 1) _
    have ht2 : ∑ j : Fin n, ∑ ℓ ∈ Finset.range (k j),
        yl (bd (T j) (bd ((k j - ℓ - 1) • addBasis eAdd j) (f.1 (addBasis eAdd j, T j)))) m =
      ∑ j : Fin n, ∑ ℓ ∈ Finset.range (k j),
        yl ((endA eAdd hAct j ^ (k j - ℓ - 1) * tailEndProd (endA eAdd hAct) k j)
          (f.1 (addBasis eAdd j, T j))) m :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ by
        rw [bd_tailSum_bd_nsmul hTriv hAct eAdd k j (k j - ℓ - 1)]
    rw [ht1, ht2, ← hcomb]; abel
  -- Step 4: expand the inner f(e_j, ·) and yl(·, m) using trivial_cocycle_apply_sum_nsmul
  rw [hstep3]
  have hf_m : ∀ j : Fin n, f.1 (addBasis eAdd j, m) =
      ∑ u : Fin n, lam u • f.1 (addBasis eAdd j, addBasis eAdd u) := fun j ↦
    trivial_cocycle_apply_sum_nsmul hTriv hAct eAdd hd hcoc (addBasis eAdd j) hlam
  have hf_T : ∀ j : Fin n, f.1 (addBasis eAdd j, T j) =
      ∑ i ∈ Finset.univ.filter (j < ·), k i • f.1 (addBasis eAdd j, addBasis eAdd i) := fun j ↦ by
    have hT_eq : T j = ∑ i : Fin n, (if j < i then k i else 0) • addBasis eAdd i := by
      dsimp only [T]; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    have hcoeff : ∀ i : Fin n, (if j < i then k i else 0) < d i := fun i ↦ by
      split_ifs
      · exact hk i
      · have := hd i; omega
    rw [hT_eq, trivial_cocycle_apply_sum_nsmul hTriv hAct eAdd hd hcoc _ hcoeff, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  have hf_diag : ∀ (j : Fin n) {ℓ : ℕ}, ℓ < d j →
      f.1 (addBasis eAdd j, ℓ • addBasis eAdd j) = ℓ • f.1 (addBasis eAdd j, addBasis eAdd j) := by
    intro j ℓ hℓ
    have hsingle : ℓ • addBasis eAdd j =
        ∑ r : Fin n, (if r = j then ℓ else 0) • addBasis eAdd r := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hrj; simp [hrj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hcoeff : ∀ r : Fin n, (if r = j then ℓ else 0) < d r := fun r ↦ by
      split_ifs with hrj
      · subst hrj; exact hℓ
      · have := hd r; omega
    rw [hsingle, trivial_cocycle_apply_sum_nsmul hTriv hAct eAdd hd hcoc _ hcoeff,
      Finset.sum_eq_single j]
    · simp
    · intro r _ hrj; simp [hrj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [hf_m j, map_sum]
      exact Finset.sum_congr rfl fun u _ ↦ map_nsmul _ _ _
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [hf_T j, map_sum, hyl_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_nsmul, yl_sum_nsmul_addBasis hAct eAdd]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [map_nsmul, mul_comm (k i), mul_nsmul']
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hlt : ℓ < d j := lt_trans (Finset.mem_Ico.mp hℓ).2 (hk j)
    rw [hf_diag j hlt, map_nsmul, yl_sum_nsmul_addBasis hAct eAdd]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [map_nsmul, mul_comm ℓ, mul_nsmul']

/-- Independence of $f$ from $(\gamma_i)$ when $H$ is trivial (Section 3.2, line 1391): if two
total $2$-cocycles $(\alpha_{\gamma_1}, -f_1)$ and $(\alpha_{\gamma_2}, -f_2)$ agree on all
basis pairs $(e_j, e_i)$, then $f_1 = f_2$. -/
theorem trivial_cocycle_indep_gamma (hTriv : LeftBrace.IsTrivial H)
    (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    {γ₁ γ₂ : Fin n → I} {f₁ f₂ : AddGroup.pointedTwoCochains H I}
    (hcoc₁ : ((stdSymmCocycleOn eAdd hd γ₁).1, -f₁) ∈ twoCocycles hAct)
    (hcoc₂ : ((stdSymmCocycleOn eAdd hd γ₂).1, -f₂) ∈ twoCocycles hAct)
    (hagree : ∀ j i : Fin n,
      f₁.1 (addBasis eAdd j, addBasis eAdd i) = f₂.1 (addBasis eAdd j, addBasis eAdd i)) :
    f₁ = f₂ := by
  apply Subtype.ext; ext ⟨h, l⟩
  have hlt_h : ∀ j : Fin n, (eAdd.symm h j).val < d j := fun j ↦ by
    have : NeZero (d j) := ⟨by have := hd j; omega⟩
    exact ZMod.val_lt _
  have hlt_l : ∀ u : Fin n, (eAdd.symm l u).val < d u := fun u ↦ by
    have : NeZero (d u) := ⟨by have := hd u; omega⟩
    exact ZMod.val_lt _
  rw [sum_zmod_val_smul_addBasis eAdd hd h, sum_zmod_val_smul_addBasis eAdd hd l,
    trivial_cocycle_formula hTriv hAct eAdd hd hcoc₁ hlt_h hlt_l,
    trivial_cocycle_formula hTriv hAct eAdd hd hcoc₂ hlt_h hlt_l]
  simp_rw [hagree]

end CocycleFormula

section SocleSpecialization

variable {H I : Type*} [LeftBrace H] [AddCommGroup I] {bd : H → I → I}
variable {n : ℕ} {d : Fin n → ℕ}

/-- Section 3.3 preamble: when $B = 0$ ($\Yleft = 0$), `IsTrivialActionEndos d A 0` reduces to
$A_i^{d_i} = 1$ and $[A_i, A_j] = 0$ for all $i, j$. -/
theorem isTrivialActionEndos_zero_iff (A : Fin n → AddMonoid.End I) :
    IsTrivialActionEndos d A 0 ↔
      (∀ i, A i ^ d i = 1) ∧ (∀ i j, Commute (A i) (A j)) := by
  rw [isTrivialActionEndos_iff]
  refine ⟨fun h ↦ ⟨h.1, fun i j ↦ ?_⟩, fun ⟨hpow, hcomm⟩ ↦ ?_⟩
  · rcases lt_trichotomy i j with hij | rfl | hji
    · exact h.2.1 i j hij
    · exact Commute.refl _
    · exact (h.2.1 j i hji).symm
  · refine ⟨hpow, fun i j _ ↦ hcomm i j, fun i ↦ by simp, fun i ↦ by simpa using hpow i,
      fun i j _ ↦ by simpa using hcomm i j, fun i ↦ by simp, fun i j _ ↦ by simp⟩

private lemma endB_zero_apply (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hAct : LeftBrace.IsExtensionAction H I bd 0) (i : Fin n) (y : I) :
    endB eAdd hAct i y = 0 := rfl

/-- Section 3.3 preamble ($T_1$ when $\Yleft = 0$):
`cohomT1 ... x j i = d i • x.2 j i + x.1 i - A j (x.1 i)`. -/
theorem cohomT1_trivial_socle_apply (hTriv : LeftBrace.IsTrivial H)
    (hAct : LeftBrace.IsExtensionAction H I bd 0)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (x : (Fin n → I) × (Fin n → Fin n → I)) (j i : Fin n) :
    cohomT1 hAct eAdd hd (trivialMulEquiv hTriv eAdd) x j i =
      d i • x.2 j i + x.1 i - endA eAdd hAct j (x.1 i) :=
  cohomT1_trivial_apply hTriv hAct eAdd hd x j i

/-- Section 3.3 preamble ($T_2$ when $\Yleft = 0$):
`cohomT2 ... x j i = ∑ ℓ ∈ Finset.range (d j), (A j ^ ℓ) (x.2 j i)`. -/
theorem cohomT2_trivial_socle_apply (hTriv : LeftBrace.IsTrivial H)
    (hAct : LeftBrace.IsExtensionAction H I bd 0)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (x : (Fin n → I) × (Fin n → Fin n → I)) (j i : Fin n) :
    cohomT2 hAct eAdd hd (trivialMulEquiv hTriv eAdd) x j i =
      ∑ ℓ ∈ Finset.range (d j), (endA eAdd hAct j ^ ℓ) (x.2 j i) := by
  rw [cohomT2_trivial_apply hTriv hAct eAdd hd, endB_zero_apply, endB_zero_apply,
    add_zero, sub_zero]
  exact Finset.sum_range_reflect (fun ℓ ↦ (endA eAdd hAct j ^ ℓ) (x.2 j i)) (d j)

/-- Section 3.3 preamble ($T_3$ when $\Yleft = 0$):
`cohomT3 ... x q k = x.2 i k + A i (x.2 j k) - x.2 j k - A j (x.2 i k)`. -/
theorem cohomT3_trivial_socle_apply (hTriv : LeftBrace.IsTrivial H)
    (hAct : LeftBrace.IsExtensionAction H I bd 0)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (x : (Fin n → I) × (Fin n → Fin n → I)) (q : {q : Fin n × Fin n // q.1 < q.2}) (k : Fin n) :
    cohomT3 hAct eAdd hd (trivialMulEquiv hTriv eAdd) x q k =
      x.2 q.1.1 k + endA eAdd hAct q.1.1 (x.2 q.1.2 k) -
        x.2 q.1.2 k - endA eAdd hAct q.1.2 (x.2 q.1.1 k) := by
  rw [cohomT3_trivial_apply hTriv hAct eAdd hd, endB_zero_apply, endB_zero_apply,
    add_zero, sub_zero]
  abel

/-- Section 3.3 preamble ($S$ when $\Yleft = 0$):
`cohomS ... t₀ = (fun i ↦ d i • t₀ i, fun j i ↦ A j (t₀ i) - t₀ i)`. -/
theorem cohomS_trivial_socle_apply (hTriv : LeftBrace.IsTrivial H)
    (hAct : LeftBrace.IsExtensionAction H I bd 0)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i) (t₀ : Fin n → I) :
    cohomS hAct eAdd (trivialMulEquiv hTriv eAdd) t₀ =
      (fun i ↦ d i • t₀ i, fun j i ↦ endA eAdd hAct j (t₀ i) - t₀ i) := by
  refine Prod.ext (funext fun i ↦ cohomS_trivial_apply_fst hTriv hAct eAdd t₀ i)
    (funext fun j ↦ funext fun i ↦ ?_)
  rw [cohomS_trivial_apply_snd hTriv hAct eAdd hd, endB_zero_apply, add_zero]

/-- Equation `[3.15]`: specialization of `trivial_cocycle_formula` to the
socle case $\Yleft = 0$. -/
theorem trivial_socle_cocycle_formula (hTriv : LeftBrace.IsTrivial H)
    (hAct : LeftBrace.IsExtensionAction H I bd 0)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    {γ : Fin n → I} {f : AddGroup.pointedTwoCochains H I}
    (hcoc : ((stdSymmCocycleOn eAdd hd γ).1, -f) ∈ twoCocycles hAct)
    {k lam : Fin n → ℕ} (hk : ∀ j : Fin n, k j < d j) (hlam : ∀ u : Fin n, lam u < d u) :
    f.1 (∑ j : Fin n, k j • addBasis eAdd j, ∑ u : Fin n, lam u • addBasis eAdd u) =
      ∑ j : Fin n, ∑ ℓ ∈ Finset.range (k j), ∑ u : Fin n,
        lam u • ((endA eAdd hAct j ^ (k j - ℓ - 1) * tailEndProd (endA eAdd hAct) k j)
          (f.1 (addBasis eAdd j, addBasis eAdd u))) := by
  rw [trivial_cocycle_formula hTriv hAct eAdd hd hcoc hk hlam]
  simp

end SocleSpecialization

section ErratumAndWitnesses

private abbrev z3Pair := ZMod 3 × ZMod 3

private def negEndZ3 : AddMonoid.End z3Pair :=
  AddMonoidHom.mk' (fun v : z3Pair ↦ -v) (fun x y ↦ neg_add x y)

private def nilpEndZ3 : AddMonoid.End z3Pair :=
  AddMonoidHom.mk' (fun v : z3Pair ↦ (v.2, 0)) (fun _ _ ↦ by ext <;> simp)

private def witnessA : Fin 2 → AddMonoid.End z3Pair := ![negEndZ3, 1]

private def witnessB : Fin 2 → AddMonoid.End z3Pair := ![nilpEndZ3, 0]

private abbrev witnessD : Fin 2 → ℕ := fun _ ↦ 6

private abbrev witnessH := TrivialLeftBrace (Fin 2 → ZMod 6)

private abbrev witnessEAdd : (∀ _ : Fin 2, ZMod 6) ≃+ witnessH where
  toFun := TrivialLeftBrace.ofAdd
  invFun := TrivialLeftBrace.toAdd
  left_inv _ := rfl
  right_inv _ := TrivialLeftBrace.ext rfl
  map_add' _ _ := rfl

private lemma witness_isTrivialActionEndos :
    IsTrivialActionEndos witnessD witnessA witnessB := by
  have hneg6 : negEndZ3 ^ 6 = 1 := by
    ext ⟨x, y⟩ <;> [revert x y; revert x y] <;> decide
  have hnilp6 : (6 : ℕ) • nilpEndZ3 = 0 := by
    ext ⟨x, y⟩ <;> [revert x y; revert x y] <;> decide
  have hsub6 : (negEndZ3 - negEndZ3 * nilpEndZ3) ^ 6 = 1 := by
    ext ⟨x, y⟩ <;> [revert x y; revert x y] <;> decide
  have hbr0 : nilpEndZ3 * negEndZ3 - negEndZ3 * nilpEndZ3 =
      nilpEndZ3 * negEndZ3 * nilpEndZ3 := by
    ext ⟨x, y⟩ <;> [revert x y; revert x y] <;> decide
  rw [isTrivialActionEndos_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_,
    fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i
    · exact hneg6
    · simp [witnessA]
  · fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · exact Commute.one_right _
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  · fin_cases i
    · exact hnilp6
    · simp [witnessB]
  · fin_cases i
    · exact hsub6
    · simp [witnessA, witnessB]
  · fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · change Commute (negEndZ3 - negEndZ3 * nilpEndZ3) (1 - 1 * 0)
      rw [mul_zero, sub_zero]; exact Commute.one_right _
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  · fin_cases i
    · exact hbr0
    · simp [witnessB]
  · fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · simp [witnessA, witnessB]
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)

private lemma witness_isExtensionAction :
    LeftBrace.IsExtensionAction witnessH z3Pair
      (trivialActionBd witnessEAdd witnessA) (trivialActionYl witnessEAdd witnessB) :=
  isExtensionAction_trivialAction TrivialLeftBrace.isTrivial witnessEAdd
    witness_isTrivialActionEndos

private lemma witness_endA :
    endA witnessEAdd witness_isExtensionAction = witnessA :=
  endA_trivialActionBd TrivialLeftBrace.isTrivial witnessEAdd witness_isTrivialActionEndos

private lemma witness_endB :
    endB witnessEAdd witness_isExtensionAction = witnessB :=
  endB_trivialActionYl TrivialLeftBrace.isTrivial witnessEAdd witness_isTrivialActionEndos

/-- Counterexample to the printed line 1380 formula `cohomSTrivialPaperRaw` in Remark
`\label{T_1, T2, T3 y S cuando H es trivial}`: on the nontrivial trivial left brace
$H = \mathrm{TrivialLeftBrace}(\mathbb{Z}/6\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z})$ acting on
$I = \mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ via $A = (-\mathrm{id}, \mathrm{id})$
and $B = ((x, y) \mapsto (y, 0), 0)$, there exists $t_0 : \mathrm{Fin}\,2 \to I$ such that the
printed expression `cohomSTrivialPaperRaw ... t₀` differs from `cohomS ... t₀` and does not lie in
$\ker T_1 \cap \ker T_2 \cap \ker T_3$. -/
theorem exists_counterexample_cohomSTrivialPaperRaw_not_mem_ker :
    ∃ (H I : Type) (instH : LeftBrace H) (instI : AddCommGroup I)
      (hTriv : @LeftBrace.IsTrivial H instH)
      (bd : H → I → I) (yl : I → H → I)
      (hAct : @LeftBrace.IsExtensionAction H I instH instI bd yl)
      (eAdd : (∀ _ : Fin 2, ZMod 6) ≃+ H) (hd : ∀ _ : Fin 2, 2 ≤ (6 : ℕ))
      (t₀ : Fin 2 → I),
      Nontrivial H ∧ Nontrivial I ∧
        cohomSTrivialPaperRaw hAct eAdd t₀ ≠
          cohomS hAct eAdd (trivialMulEquiv hTriv eAdd) t₀ ∧
        cohomSTrivialPaperRaw hAct eAdd t₀ ∉
          (cohomT1 hAct eAdd hd (trivialMulEquiv hTriv eAdd)).ker ⊓
          (cohomT2 hAct eAdd hd (trivialMulEquiv hTriv eAdd)).ker ⊓
          (cohomT3 hAct eAdd hd (trivialMulEquiv hTriv eAdd)).ker := by
  let hd : ∀ _ : Fin 2, 2 ≤ (6 : ℕ) := fun _ ↦ by decide
  let t₀ : Fin 2 → z3Pair := ![0, (0, 1)]
  let hAct := witness_isExtensionAction
  let raw := cohomSTrivialPaperRaw hAct witnessEAdd t₀
  have hne : raw ≠ cohomS hAct witnessEAdd (trivialMulEquiv TrivialLeftBrace.isTrivial
      witnessEAdd) t₀ := by
    intro heq
    have h10 := congrFun (congrFun (congrArg Prod.snd heq) 1) 0
    rw [cohomSTrivialPaperRaw_apply_snd,
      cohomS_trivial_apply_snd TrivialLeftBrace.isTrivial hAct witnessEAdd hd,
      witness_endA, witness_endB] at h10
    revert h10; decide
  have hnotker : raw ∉
      (cohomT1 hAct witnessEAdd hd (trivialMulEquiv TrivialLeftBrace.isTrivial witnessEAdd)).ker ⊓
      (cohomT2 hAct witnessEAdd hd (trivialMulEquiv TrivialLeftBrace.isTrivial witnessEAdd)).ker ⊓
      (cohomT3 hAct witnessEAdd hd
        (trivialMulEquiv TrivialLeftBrace.isTrivial witnessEAdd)).ker := by
    intro hmem
    have hT3 : cohomT3 hAct witnessEAdd hd
        (trivialMulEquiv TrivialLeftBrace.isTrivial witnessEAdd) raw
        ⟨(0, 1), by decide⟩ 0 = 0 :=
      congrFun (congrFun hmem.2 ⟨(0, 1), by decide⟩) 0
    rw [cohomT3_trivial_apply TrivialLeftBrace.isTrivial hAct witnessEAdd hd] at hT3
    simp only [raw, cohomSTrivialPaperRaw_apply_snd,
      witness_endA, witness_endB] at hT3
    revert hT3; decide
  have hntH : Nontrivial witnessH :=
    ⟨⟨TrivialLeftBrace.ofAdd 0, TrivialLeftBrace.ofAdd (fun _ ↦ 1), fun h ↦
      absurd (congrFun (congrArg TrivialLeftBrace.toAdd h) 0) (by decide)⟩⟩
  exact ⟨witnessH, z3Pair, inferInstance, inferInstance, TrivialLeftBrace.isTrivial,
    trivialActionBd witnessEAdd witnessA, trivialActionYl witnessEAdd witnessB, hAct,
    witnessEAdd, hd, t₀, hntH, ⟨⟨(0, 0), (1, 0), by decide⟩⟩, hne, hnotker⟩

/-- Positive non-vacuity witness for Theorem `\label{formula para f}` (`trivial_cocycle_formula`):
on nontrivial $H = \mathrm{TrivialLeftBrace}(\mathbb{Z}/6\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z})$
and $I = \mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ with $A \ne 1$ and $B \ne 0$, there
exists a genuine nonzero total $2$-cocycle $(\alpha_\gamma, -f) \in Z^2$ and exponents
$k, \lambda$ with $k_j, \lambda_u < d_j$ such that the `B`-dependent terms in
`trivial_cocycle_formula` are nonzero and the formula evaluates to a nonzero value. -/
theorem exists_nontrivial_trivial_cocycle_formula :
    ∃ (H I : Type) (instH : LeftBrace H) (instI : AddCommGroup I)
      (_hTriv : @LeftBrace.IsTrivial H instH)
      (bd : H → I → I) (yl : I → H → I)
      (hAct : @LeftBrace.IsExtensionAction H I instH instI bd yl)
      (eAdd : (∀ _ : Fin 2, ZMod 6) ≃+ H) (hd : ∀ _ : Fin 2, 2 ≤ (6 : ℕ))
      (γ : Fin 2 → I) (f : AddGroup.pointedTwoCochains H I)
      (_hcoc : ((stdSymmCocycleOn eAdd hd γ).1, -f) ∈ twoCocycles hAct)
      (k lam : Fin 2 → ℕ) (_hk : ∀ j, k j < 6) (_hlam : ∀ u, lam u < 6),
      Nontrivial H ∧ Nontrivial I ∧
        endA eAdd hAct ≠ 1 ∧ endB eAdd hAct ≠ 0 ∧ f ≠ 0 ∧
        (∑ j : Fin 2, ∑ ℓ ∈ Finset.range (k j), ∑ i ∈ Finset.univ.filter (j < ·), ∑ u : Fin 2,
          (k i * lam u) • (endB eAdd hAct u
            ((endA eAdd hAct j ^ (k j - ℓ - 1) * tailEndProd (endA eAdd hAct) k j)
              (f.1 (addBasis eAdd j, addBasis eAdd i))))) ≠ 0 ∧
        (∑ j : Fin 2, ∑ ℓ ∈ Finset.Ico 1 (k j), ∑ u : Fin 2,
          (ℓ * lam u) • (endB eAdd hAct u
            ((endA eAdd hAct j ^ ℓ * tailEndProd (endA eAdd hAct) k j)
              (f.1 (addBasis eAdd j, addBasis eAdd j))))) ≠ 0 ∧
        f.1 (∑ j : Fin 2, k j • addBasis eAdd j, ∑ u : Fin 2, lam u • addBasis eAdd u) =
          (∑ j : Fin 2, ∑ ℓ ∈ Finset.range (k j), ∑ u : Fin 2,
            lam u • ((endA eAdd hAct j ^ (k j - ℓ - 1) * tailEndProd (endA eAdd hAct) k j)
              (f.1 (addBasis eAdd j, addBasis eAdd u)))) +
          (∑ j : Fin 2, ∑ ℓ ∈ Finset.range (k j), ∑ i ∈ Finset.univ.filter (j < ·), ∑ u : Fin 2,
            (k i * lam u) • (endB eAdd hAct u
              ((endA eAdd hAct j ^ (k j - ℓ - 1) * tailEndProd (endA eAdd hAct) k j)
                (f.1 (addBasis eAdd j, addBasis eAdd i))))) +
          (∑ j : Fin 2, ∑ ℓ ∈ Finset.Ico 1 (k j), ∑ u : Fin 2,
            (ℓ * lam u) • (endB eAdd hAct u
              ((endA eAdd hAct j ^ ℓ * tailEndProd (endA eAdd hAct) k j)
                (f.1 (addBasis eAdd j, addBasis eAdd j))))) := by
  let hd : ∀ _ : Fin 2, 2 ≤ (6 : ℕ) := fun _ ↦ by decide
  let hr : ∀ _ : Fin 2, 1 ≤ (6 : ℕ) := fun _ ↦ by decide
  let hAct := witness_isExtensionAction
  let eMul := trivialMulEquiv TrivialLeftBrace.isTrivial witnessEAdd
  let t₀ : Fin 2 → z3Pair := ![(0, 1), (0, 1)]
  let x : ↥((cohomT1 hAct witnessEAdd hd eMul).ker ⊓
      (cohomT2 hAct witnessEAdd hd eMul).ker ⊓
      (cohomT3 hAct witnessEAdd hd eMul).ker) :=
    ⟨cohomS hAct witnessEAdd eMul t₀, cohomS_range_le hAct witnessEAdd hd eMul ⟨t₀, rfl⟩⟩
  let f : AddGroup.pointedTwoCochains witnessH z3Pair :=
    fConstructed hAct witnessEAdd hd eMul x.1.1 x.1.2
  have hcoc : ((stdSymmCocycleOn witnessEAdd hd x.1.1).1, -f) ∈ twoCocycles hAct := by
    have h := (cohomDataToTwoCocycle hAct witnessEAdd hd eMul hr x).2
    rwa [cohomDataToTwoCocycle_def] at h
  have hf_basis : ∀ j i : Fin 2,
      f.1 (addBasis witnessEAdd j, addBasis witnessEAdd i) =
        witnessA j (t₀ i) - t₀ i + witnessB i (witnessA j (t₀ j)) := fun j i ↦ by
    have hmem := x.2
    have hT1 : ∀ (j' : Fin 2) (i' : Fin 2),
        (6 : ℕ) • x.1.2 j' i' + ∑ r ∈ Finset.Ico 1 6,
          (stdSymmCocycleOn witnessEAdd hd x.1.1).1.1
            (sigma (mulBasis eMul j') (addBasis witnessEAdd i'),
              r • sigma (mulBasis eMul j') (addBasis witnessEAdd i')) -
          trivialActionBd witnessEAdd witnessA (mulBasis eMul j') (x.1.1 i') = 0 :=
      fun j' i' ↦ by
        have h := congrFun (congrFun hmem.1.1 j') i'
        rwa [cohomT1_apply, Pi.zero_apply, Pi.zero_apply] at h
    have hcomm : ∀ (i' : Fin 2) (j' k' : Fin 2),
        fMagmaF (trivialActionBd witnessEAdd witnessA) (trivialActionYl witnessEAdd witnessB)
          witnessEAdd hd eMul x.1.1 x.1.2 (.of j') (.of k') (addBasis witnessEAdd i') =
        fMagmaF (trivialActionBd witnessEAdd witnessA) (trivialActionYl witnessEAdd witnessB)
          witnessEAdd hd eMul x.1.1 x.1.2 (.of k') (.of j') (addBasis witnessEAdd i') := by
      intro i' j' k'
      rcases lt_trichotomy j' k' with hjk | rfl | hkj
      · have h := congrFun (congrFun hmem.2 ⟨(j', k'), hjk⟩) i'
        rw [cohomT3_apply, Pi.zero_apply, Pi.zero_apply] at h
        exact (sub_eq_zero.mp h).symm
      · rfl
      · have h := congrFun (congrFun hmem.2 ⟨(k', j'), hkj⟩) i'
        rw [cohomT3_apply, Pi.zero_apply, Pi.zero_apply] at h
        exact sub_eq_zero.mp h
    have hord : ∀ (i' : Fin 2) (j' : Fin 2),
        ∑ ℓ ∈ Finset.range 6,
          trivialActionBd witnessEAdd witnessA (mulBasis eMul j' ^ (6 - 1 - ℓ))
            (f1Induced witnessEAdd hd eMul x.1.1 x.1.2 j'
              (sigma (mulBasis eMul j' ^ ℓ) (addBasis witnessEAdd i'))) +
        ∑ ℓ ∈ Finset.Ico 1 6,
          trivialActionYl witnessEAdd witnessB
            (trivialActionBd witnessEAdd witnessA (mulBasis eMul j' ^ ℓ)
              (f1Induced witnessEAdd hd eMul x.1.1 x.1.2 j' (mulShift (mulBasis eMul j') ℓ)))
            (addBasis witnessEAdd i') -
        ∑ ℓ ∈ Finset.Ico 1 6,
          trivialActionYl witnessEAdd witnessB
            (trivialActionBd witnessEAdd witnessA (mulBasis eMul j' ^ (ℓ + 1))
              ((stdSymmCocycleOn witnessEAdd hd x.1.1).1.1
                (mulBasis eMul j', mulShift (mulBasis eMul j') ℓ)))
            (addBasis witnessEAdd i') = 0 :=
      fun i' j' ↦ by
        have h := congrFun (congrFun hmem.1.2 j') i'
        rwa [cohomT2_apply, Pi.zero_apply, Pi.zero_apply] at h
    have hb := fConstructed_mulBasis_addBasis hAct witnessEAdd hd eMul hT1 hr hcomm hord j i
    rw [mulBasis_trivialMulEquiv] at hb
    change f.1 (addBasis witnessEAdd j, addBasis witnessEAdd i) = _
    rw [hb]
    change (cohomS hAct witnessEAdd eMul t₀).2 j i = _
    rw [cohomS_trivial_apply_snd TrivialLeftBrace.isTrivial hAct witnessEAdd hd,
      witness_endA, witness_endB]
  let k : Fin 2 → ℕ := ![3, 1]
  let lam : Fin 2 → ℕ := ![1, 0]
  have hk : ∀ j : Fin 2, k j < 6 := fun j ↦ by fin_cases j <;> decide
  have hlam : ∀ u : Fin 2, lam u < 6 := fun u ↦ by fin_cases u <;> decide
  have hAne : endA witnessEAdd hAct ≠ 1 := by
    intro h1; rw [witness_endA] at h1
    have hv := congrFun (congrArg DFunLike.coe (congrFun h1 0)) (1, 0)
    revert hv; decide
  have hBne : endB witnessEAdd hAct ≠ 0 := by
    intro h0; rw [witness_endB] at h0
    have hv := congrFun (congrArg DFunLike.coe (congrFun h0 0)) (0, 1)
    revert hv; decide
  have hfne : f ≠ 0 := by
    intro h0
    have hv : f.1 (addBasis witnessEAdd 0, addBasis witnessEAdd 1) = 0 :=
      congrFun (congrArg Subtype.val h0) _
    rw [hf_basis 0 1] at hv; revert hv; decide
  have ht2_ne : (∑ j : Fin 2, ∑ ℓ ∈ Finset.range (k j), ∑ i ∈ Finset.univ.filter (j < ·),
      ∑ u : Fin 2, (k i * lam u) • (endB witnessEAdd hAct u
        ((endA witnessEAdd hAct j ^ (k j - ℓ - 1) * tailEndProd (endA witnessEAdd hAct) k j)
          (f.1 (addBasis witnessEAdd j, addBasis witnessEAdd i))))) ≠ 0 := by
    simp_rw [witness_endA, witness_endB, hf_basis, tailEndProd_def, orderedEndProd_def]
    decide
  have ht3_ne : (∑ j : Fin 2, ∑ ℓ ∈ Finset.Ico 1 (k j), ∑ u : Fin 2,
      (ℓ * lam u) • (endB witnessEAdd hAct u
        ((endA witnessEAdd hAct j ^ ℓ * tailEndProd (endA witnessEAdd hAct) k j)
          (f.1 (addBasis witnessEAdd j, addBasis witnessEAdd j))))) ≠ 0 := by
    simp_rw [witness_endA, witness_endB, hf_basis, tailEndProd_def, orderedEndProd_def]
    decide
  have hntH : Nontrivial witnessH :=
    ⟨⟨TrivialLeftBrace.ofAdd 0, TrivialLeftBrace.ofAdd (fun _ ↦ 1), fun h ↦
      absurd (congrFun (congrArg TrivialLeftBrace.toAdd h) 0) (by decide)⟩⟩
  exact ⟨witnessH, z3Pair, inferInstance, inferInstance, TrivialLeftBrace.isTrivial,
    trivialActionBd witnessEAdd witnessA, trivialActionYl witnessEAdd witnessB, hAct,
    witnessEAdd, hd, x.1.1, f, hcoc, k, lam, hk, hlam, hntH,
    ⟨⟨(0, 0), (1, 0), by decide⟩⟩, hAne, hBne, hfne, ht2_ne, ht3_ne,
    trivial_cocycle_formula TrivialLeftBrace.isTrivial hAct witnessEAdd hd hcoc hk hlam⟩

end ErratumAndWitnesses

end Papers.arxiv_2506_12341
