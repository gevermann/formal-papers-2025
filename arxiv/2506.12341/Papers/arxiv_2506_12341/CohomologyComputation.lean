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

public import Papers.arxiv_2506_12341.CocycleFactorization

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Coboundary Characterization and Explicit Computation of $\mathrm{Ho}^2$

Characterization of $2$-coboundaries $(\alpha_\gamma, -f) \in \mathrm{im}(\partial + D)$ via
explicit generator equations `[2.24]`, the explicit $\mathbb{Z}$-linear
maps $T_1, T_2, T_3, S$, the cocycle map $T : \ker T_1 \cap \ker T_2 \cap \ker T_3 \to Z^2$,
the additive group isomorphism
$\overline{T} : (\ker T_1 \cap \ker T_2 \cap \ker T_3) / \mathrm{im}\,S \simeq_+
\mathrm{Ho}^2_{\blackdiamond, \Yleft}(H, I)$,
specializations of $T_2, T_3, S$ when $\Yleft = 0$, and
nontrivial positive and negative separation witnesses.

## Main declarations

- `stdSymmCocycleOn_pair_neg_mem_range_totalDiff₁_iff`,
  `CohomologyH2.mk_stdSymmCocycleOn_eq_zero_iff`: coboundary characterization `[2.24]`.
- `cohomT1`, `cohomT2`, `cohomT3`, `cohomS`, `cohomS_range_le`, `cohomDataToTwoCocycle`,
  `cohomologyDataEquiv`, `cohomologyDataEquiv_mk`, `cohomologyDataEquiv_symm_mk_stdSymmCocycleOn`:
  linear maps $T_1, T_2, T_3, S, T$ and explicit cohomology isomorphism $\overline{T}$.
- `cohomT2_zero_apply`, `cohomT3_zero_apply`, `cohomS_zero_apply`: $\Yleft = 0$ simplifications.
- `exists_nontrivial_cohomologyDataEquiv`, `exists_nontrivial_mem_ker_cohomT1_not_ker_cohomT2`,
  `exists_nontrivial_mem_ker_cohomT1_cohomT2_not_ker_cohomT3`: nontrivial witnesses.

## Source correspondence

From `Coh_Linear_Cycle_Sets_Adjoint_Group_Finite_Abelian_21-09-25.tex`, Section 2.2.3
(`Computing the cohomology`, lines 1114–1218):
- Theorem (`\label{cobordes Bne0}`, `[2.24]`):
  `stdSymmCocycleOn_pair_neg_mem_range_totalDiff₁_iff`,
  `CohomologyH2.mk_stdSymmCocycleOn_eq_zero_iff`.
- Corollary: `cohomT1`, `cohomT2`, `cohomT3`, `cohomS`,
  `cohomS_range_le`, `cohomDataToTwoCocycle`, `cohomologyDataEquiv`.
- Remark: `cohomT2_zero_apply`, `cohomT3_zero_apply`,
  `cohomS_zero_apply`.

## Formalization Notes

- **Erratum 1 (lines 1116, 1161–1165, 1186)**: In Theorem `\label{cobordes Bne0}` (`[2.24]`), its
  proof, and the coboundary map $S$, the last sum prints $e_i \blackdiamond t_k$ instead of
  $a_j \blackdiamond t_k$ (propagating the line 509 typo $l \blackdiamond t(h)$ in
  $(\partial_{\mathrm{h}}^{11} + D_{01}^{11})(t)(h, l)$ evaluated at $(h, l) = (a_j, e_i)$).
  Here `stdSymmCocycleOn_pair_neg_mem_range_totalDiff₁_iff` and `cohomS` use the true term
  $a_j \blackdiamond t_k$ matching `dhD11`.
-/

public section

open YangBaxter.CycleSet (sigma)

namespace Papers.arxiv_2506_12341

section Helpers

private lemma mul_comm_of_eMul {H : Type*} [Monoid H] {s : ℕ} {r : Fin s → ℕ}
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) (x y : H) : x * y = y * x := by
  apply eMul.symm.injective; rw [map_mul, map_mul, mul_comm]

private lemma nsmul_addBasis_eq {H : Type*} [AddCommMonoid H] {n : ℕ} {d : Fin n → ℕ}
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (k : ℕ) (i : Fin n) :
    k • addBasis eAdd i = eAdd (Pi.single i (k : ZMod (d i))) := by
  apply eAdd.symm.injective
  rw [addBasis_apply, map_nsmul, eAdd.symm_apply_apply, eAdd.symm_apply_apply]
  ext j; by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private lemma d_nsmul_addBasis {H : Type*} [AddCommMonoid H] {n : ℕ} {d : Fin n → ℕ}
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (i : Fin n) : d i • addBasis eAdd i = 0 := by
  rw [nsmul_addBasis_eq, ZMod.natCast_self, Pi.single_zero, map_zero]


end Helpers

section CoboundaryAndCohomology

variable {H I : Type*} [LeftBrace H] [AddCommGroup I] {bd : H → I → I} {yl : I → H → I}
variable {n s : ℕ} {d : Fin n → ℕ} {r : Fin s → ℕ}

private def oneCochainFromBasis (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (t₀ : Fin n → I) :
    AddGroup.pointedOneCochains H I :=
  ⟨fun h ↦ ∑ k : Fin n, (eAdd.symm h k).val • t₀ k, by
    rw [AddGroup.mem_pointedOneCochains_iff, map_zero]
    exact Finset.sum_eq_zero fun _ _ ↦ by simp⟩

private lemma oneCochainFromBasis_addBasis (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) (t₀ : Fin n → I) (i : Fin n) :
    (oneCochainFromBasis eAdd t₀).1 (addBasis eAdd i) = t₀ i := by
  dsimp only [oneCochainFromBasis]
  rw [addBasis_apply, eAdd.symm_apply_apply, Finset.sum_eq_single i]
  · have h1val : (1 : ZMod (d i)).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hd i; omega)]
    simp [h1val]
  · intro k _ hki; simp [hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma trivialCoboundary₁_oneCochainFromBasis (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (hd : ∀ i, 2 ≤ d i) {γ t₀ : Fin n → I} (htγ : ∀ i : Fin n, d i • t₀ i = γ i) :
    AddGroup.trivialCoboundary₁ToSymm H I (oneCochainFromBasis eAdd t₀) =
      (stdSymmCocycleOn eAdd hd γ).1 := by
  ext ⟨h, l⟩
  rw [AddGroup.trivialCoboundary₁ToSymm_apply, stdSymmCocycleOn_apply]
  dsimp only [oneCochainFromBasis]
  rw [map_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have : NeZero (d i) := ⟨by have := hd i; omega⟩
  let a := eAdd.symm h i
  let b := eAdd.symm l i
  have ha : a.val < d i := ZMod.val_lt a
  have hb : b.val < d i := ZMod.val_lt b
  change b.val • t₀ i - (a + b).val • t₀ i + a.val • t₀ i =
    if d i ≤ a.val + b.val then γ i else 0
  rw [ZMod.val_add]
  by_cases hab : d i ≤ a.val + b.val
  · simp only [hab, ↓reduceIte, ← htγ i]
    have hmod : (a.val + b.val) % d i = a.val + b.val - d i := by
      rw [Nat.mod_eq_sub_mod hab, Nat.mod_eq_of_lt (by omega)]
    have hsum : b.val • t₀ i + a.val • t₀ i = (a.val + b.val - d i) • t₀ i + d i • t₀ i := by
      rw [← add_nsmul, ← add_nsmul, add_comm b.val, Nat.sub_add_cancel hab]
    rw [hmod]
    exact sub_eq_zero.mp (by rw [← sub_eq_zero.mpr hsum]; abel)
  · simp only [hab, ↓reduceIte, Nat.mod_eq_of_lt (not_le.mp hab), add_nsmul]; abel

private lemma neg_dhD11_oneCochainFromBasis_apply
    (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (t₀ : Fin n → I) (j : Fin s) (i : Fin n) :
    (-dhD11 hAct (oneCochainFromBasis eAdd t₀)).1 (mulBasis eMul j, addBasis eAdd i) =
      -∑ k : Fin n,
          (eAdd.symm (sigma (mulBasis eMul j) (addBasis eAdd i)) k).val • t₀ k +
        bd (mulBasis eMul j) (t₀ i) +
        ∑ k : Fin n,
          (eAdd.symm (mulBasis eMul j) k).val •
            yl (bd (mulBasis eMul j) (t₀ k)) (sigma (mulBasis eMul j) (addBasis eAdd i)) := by
  let a := mulBasis eMul j
  let e := addBasis eAdd i
  change -(dhD11 hAct (oneCochainFromBasis eAdd t₀) : H × H → I) (a, e) = _
  rw [dhD11_apply, oneCochainFromBasis_addBasis eAdd hd t₀ i]
  have hyl_sum : yl (bd a ((oneCochainFromBasis eAdd t₀).1 a)) (sigma a e) =
      ∑ k : Fin n, (eAdd.symm a k).val • yl (bd a (t₀ k)) (sigma a e) := by
    let φ : I →+ I := AddMonoidHom.mk' (fun y ↦ yl (bd a y) (sigma a e))
      (fun y z ↦ by rw [hAct.bd_add, hAct.yl_add_left])
    change φ (∑ k : Fin n, (eAdd.symm a k).val • t₀ k) = _
    rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ map_nsmul φ _ _
  rw [hyl_sum]; dsimp only [oneCochainFromBasis, a, e]; abel

private lemma eq_oneCochainFromBasis_of_trivialCoboundary₁
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i) {γ : Fin n → I}
    {t : AddGroup.pointedOneCochains H I}
    (ht : AddGroup.trivialCoboundary₁ToSymm H I t = (stdSymmCocycleOn eAdd hd γ).1) :
    (∀ i : Fin n, d i • t.1 (addBasis eAdd i) = γ i) ∧
      t = oneCochainFromBasis eAdd (fun i ↦ t.1 (addBasis eAdd i)) := by
  have ht0 : t.1 0 = 0 := AddGroup.mem_pointedOneCochains_iff.mp t.2
  have hnsmul : ∀ (i : Fin n) {k : ℕ}, k < d i →
      t.1 (k • addBasis eAdd i) = k • t.1 (addBasis eAdd i) := by
    intro i k; induction k with
    | zero => intro _; simp [ht0]
    | succ k ih =>
      intro hk
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hα0 : (stdSymmCocycleOn eAdd hd γ).1.1
            (addBasis eAdd i, k • addBasis eAdd i) = 0 := by
          have : NeZero (d i) := ⟨by have := hd i; omega⟩
          have h1val : (1 : ZMod (d i)).val = 1 := by
            rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hd i; omega)]
          have hkval : (k : ZMod (d i)).val = k := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          rw [nsmul_addBasis_eq, addBasis_apply]
          exact stdSymmCocycleOn_apply_single_of_lt eAdd hd γ i (by rw [h1val, hkval]; omega)
        have hev := congrFun (congrArg Subtype.val ht) (addBasis eAdd i, k • addBasis eAdd i)
        rw [AddGroup.trivialCoboundary₁ToSymm_apply, hα0, ih (by omega), ← succ_nsmul'] at hev
        conv_rhs => rw [succ_nsmul]
        exact sub_eq_zero.mp (by rw [← neg_zero, ← hev]; abel)
  have hd_eq : ∀ i : Fin n, d i • t.1 (addBasis eAdd i) = γ i := fun i ↦ by
    have hdi : 2 ≤ d i := hd i
    have hev := congrFun (congrArg Subtype.val ht) (addBasis eAdd i, (d i - 1) • addBasis eAdd i)
    have hαγ : (stdSymmCocycleOn eAdd hd γ).1.1
        (addBasis eAdd i, (d i - 1) • addBasis eAdd i) = γ i := by
      rw [nsmul_addBasis_eq, addBasis_apply]; exact stdSymmCocycleOn_apply_single_pred eAdd hd γ i
    have hd_sum : addBasis eAdd i + (d i - 1) • addBasis eAdd i = 0 := by
      rw [← succ_nsmul', show d i - 1 + 1 = d i by omega, d_nsmul_addBasis]
    rw [AddGroup.trivialCoboundary₁ToSymm_apply, hαγ, hd_sum, ht0, sub_zero,
      hnsmul i (by omega)] at hev
    rw [← hev, ← succ_nsmul, show d i - 1 + 1 = d i by omega]
  refine ⟨hd_eq, ?_⟩
  let t₁ := oneCochainFromBasis eAdd (fun i ↦ t.1 (addBasis eAdd i))
  have hker : t - t₁ ∈ AddGroup.Harr1 H I := by
    rw [AddGroup.mem_harr1_iff, map_sub, ht, trivialCoboundary₁_oneCochainFromBasis eAdd hd hd_eq,
      sub_self]
  let φ : H →+ I := AddGroup.harr1EquivAddMonoidHom H I ⟨t - t₁, hker⟩
  have hφ_basis : ∀ i : Fin n, φ (addBasis eAdd i) = 0 := fun i ↦ by
    change (t - t₁).1 (addBasis eAdd i) = 0
    rw [AddSubgroup.coe_sub, Pi.sub_apply, oneCochainFromBasis_addBasis eAdd hd, sub_self]
  have hφ0 : ∀ h : H, φ h = 0 := fun h ↦ by
    rw [sum_zmod_val_smul_addBasis eAdd hd h, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_nsmul, hφ_basis i, smul_zero]
  exact sub_eq_zero.mp (Subtype.ext (funext hφ0))

/-- Theorem `\label{cobordes Bne0}` (`[2.24]`, with Erratum 1 repaired to $a_j \blackdiamond t_k$):
a total $2$-cocycle $(\alpha_{\gamma_1, \dots, \gamma_n}, -f)$ lies in $\mathrm{im}(\partial + D)$
if and only if there exists $t_0 : \mathrm{Fin}\,n \to I$ satisfying $d_i t_0(i) = \gamma_i$ and
the generator coboundary relations `[2.24]`. -/
theorem stdSymmCocycleOn_pair_neg_mem_range_totalDiff₁_iff
    (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) (hr : ∀ j, 1 ≤ r j)
    {γ : Fin n → I} {f : AddGroup.pointedTwoCochains H I}
    (hcoc : ((stdSymmCocycleOn eAdd hd γ).1, -f) ∈ twoCocycles hAct) :
    ((stdSymmCocycleOn eAdd hd γ).1, -f) ∈ (totalDiff₁ hAct).range ↔
      ∃ t₀ : Fin n → I,
        (∀ i : Fin n, d i • t₀ i = γ i) ∧
        (∀ (j : Fin s) (i : Fin n),
          f.1 (mulBasis eMul j, addBasis eAdd i) =
            -∑ k : Fin n,
                (eAdd.symm (sigma (mulBasis eMul j) (addBasis eAdd i)) k).val • t₀ k +
              bd (mulBasis eMul j) (t₀ i) +
              ∑ k : Fin n,
                (eAdd.symm (mulBasis eMul j) k).val •
                  yl (bd (mulBasis eMul j) (t₀ k))
                    (sigma (mulBasis eMul j) (addBasis eAdd i))) := by
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨t₀, htγ, htf⟩ ↦ ?_⟩
  · have ht1 : AddGroup.trivialCoboundary₁ToSymm H I t = (stdSymmCocycleOn eAdd hd γ).1 :=
      congrArg Prod.fst ht
    have ht2 : dhD11 hAct t = -f := congrArg Prod.snd ht
    obtain ⟨hd_eq, hteq⟩ := eq_oneCochainFromBasis_of_trivialCoboundary₁ eAdd hd ht1
    refine ⟨fun i ↦ t.1 (addBasis eAdd i), hd_eq, fun j i ↦ ?_⟩
    have hf_eq : f = -dhD11 hAct (oneCochainFromBasis eAdd fun i ↦ t.1 (addBasis eAdd i)) := by
      rw [← hteq, ht2, neg_neg]
    rw [hf_eq, neg_dhD11_oneCochainFromBasis_apply hAct eAdd hd eMul]
  · let t := oneCochainFromBasis eAdd t₀
    have ht1 : AddGroup.trivialCoboundary₁ToSymm H I t = (stdSymmCocycleOn eAdd hd γ).1 :=
      trivialCoboundary₁_oneCochainFromBasis eAdd hd htγ
    have hcoc₂ : ((stdSymmCocycleOn eAdd hd γ).1, -(-dhD11 hAct t)) ∈ twoCocycles hAct := by
      rw [neg_neg, ← ht1]; exact totalDiff₁_mem_twoCocycles hAct t
    have hf_eq : f = -dhD11 hAct t :=
      mem_twoCocycles_eq_of_mulBasis_addBasis eAdd hd eMul hr hcoc hcoc₂ fun j i ↦ by
        rw [htf j i, neg_dhD11_oneCochainFromBasis_apply hAct eAdd hd eMul]
    exact ⟨t, by rw [totalDiff₁_apply, ht1, hf_eq, neg_neg]⟩

/-- Cohomology-class form of Theorem `\label{cobordes Bne0}` (`[2.24]`): the class of
$(\alpha_\gamma, -f)$ in `CohomologyH2 hAct` vanishes iff a tuple $t_0 : \mathrm{Fin}\,n \to I$
satisfies `[2.24]`. -/
theorem CohomologyH2.mk_stdSymmCocycleOn_eq_zero_iff
    (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) (hr : ∀ j, 1 ≤ r j)
    {γ : Fin n → I} {f : AddGroup.pointedTwoCochains H I}
    (hcoc : ((stdSymmCocycleOn eAdd hd γ).1, -f) ∈ twoCocycles hAct) :
    CohomologyH2.mk ⟨((stdSymmCocycleOn eAdd hd γ).1, -f), hcoc⟩ = 0 ↔
      ∃ t₀ : Fin n → I,
        (∀ i : Fin n, d i • t₀ i = γ i) ∧
        (∀ (j : Fin s) (i : Fin n),
          f.1 (mulBasis eMul j, addBasis eAdd i) =
            -∑ k : Fin n,
                (eAdd.symm (sigma (mulBasis eMul j) (addBasis eAdd i)) k).val • t₀ k +
              bd (mulBasis eMul j) (t₀ i) +
              ∑ k : Fin n,
                (eAdd.symm (mulBasis eMul j) k).val •
                  yl (bd (mulBasis eMul j) (t₀ k))
                    (sigma (mulBasis eMul j) (addBasis eAdd i))) := by
  rw [CohomologyH2.mk_eq_zero_iff,
    stdSymmCocycleOn_pair_neg_mem_range_totalDiff₁_iff hAct eAdd hd eMul hr hcoc]

section CohomTDomain

variable (hAct : LeftBrace.IsExtensionAction H I bd yl)
variable (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
variable (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
include hAct

/-- Additive homomorphism $T_1 : I^n \oplus I^{sn} \to I^{sn}$ encoding the additive period
relations `[2.19]`. -/
def cohomT1 : (Fin n → I) × (Fin s → Fin n → I) →+ (Fin s → Fin n → I) :=
  AddMonoidHom.mk' (fun x j i ↦
    d i • x.2 j i + ∑ k ∈ Finset.Ico 1 (d i),
      (stdSymmCocycleOn eAdd hd x.1).1.1
        (sigma (mulBasis eMul j) (addBasis eAdd i),
          k • sigma (mulBasis eMul j) (addBasis eAdd i)) -
      bd (mulBasis eMul j) (x.1 i)) fun p q ↦ by
    ext j i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add, map_add, AddSubgroup.coe_add,
      Finset.sum_add_distrib, hAct.bd_add]; abel

/-- Definitional equality for `cohomT1`. -/
theorem cohomT1_def :
    (cohomT1 hAct eAdd hd eMul :
      (Fin n → I) × (Fin s → Fin n → I) → (Fin s → Fin n → I)) = fun x j i ↦
      d i • x.2 j i + ∑ k ∈ Finset.Ico 1 (d i),
        (stdSymmCocycleOn eAdd hd x.1).1.1
          (sigma (mulBasis eMul j) (addBasis eAdd i),
            k • sigma (mulBasis eMul j) (addBasis eAdd i)) -
        bd (mulBasis eMul j) (x.1 i) := by rfl

@[simp, grind =]
theorem cohomT1_apply (x : (Fin n → I) × (Fin s → Fin n → I)) (j : Fin s) (i : Fin n) :
    cohomT1 hAct eAdd hd eMul x j i =
      d i • x.2 j i + ∑ k ∈ Finset.Ico 1 (d i),
        (stdSymmCocycleOn eAdd hd x.1).1.1
          (sigma (mulBasis eMul j) (addBasis eAdd i),
            k • sigma (mulBasis eMul j) (addBasis eAdd i)) -
        bd (mulBasis eMul j) (x.1 i) := by rfl

/-- Additive homomorphism $T_2 : I^n \oplus I^{sn} \to I^{sn}$ encoding the multiplicative
cyclic-order relations `[2.23]`. -/
def cohomT2 : (Fin n → I) × (Fin s → Fin n → I) →+ (Fin s → Fin n → I) :=
  AddMonoidHom.mk' (fun x j i ↦
    ∑ ℓ ∈ Finset.range (r j),
      bd (mulBasis eMul j ^ (r j - 1 - ℓ))
        (f1Induced eAdd hd eMul x.1 x.2 j (sigma (mulBasis eMul j ^ ℓ) (addBasis eAdd i))) +
    ∑ ℓ ∈ Finset.Ico 1 (r j),
      yl (bd (mulBasis eMul j ^ ℓ)
          (f1Induced eAdd hd eMul x.1 x.2 j (mulShift (mulBasis eMul j) ℓ)))
        (addBasis eAdd i) -
    ∑ ℓ ∈ Finset.Ico 1 (r j),
      yl (bd (mulBasis eMul j ^ (ℓ + 1))
          ((stdSymmCocycleOn eAdd hd x.1).1.1 (mulBasis eMul j, mulShift (mulBasis eMul j) ℓ)))
        (addBasis eAdd i)) fun p q ↦ by
    ext j i
    have hf1 : ∀ m : H, f1Induced eAdd hd eMul (p + q).1 (p + q).2 j m =
        f1Induced eAdd hd eMul p.1 p.2 j m + f1Induced eAdd hd eMul q.1 q.2 j m := fun m ↦ by
      rw [f1Induced_apply, f1Induced_apply, f1Induced_apply]
      exact map_add (quasiLinearEval eAdd hd (mulBasis eMul j) m) (p.1, p.2 j) (q.1, q.2 j)
    simp_rw [hf1]
    simp only [Prod.fst_add, map_add, AddSubgroup.coe_add, Pi.add_apply, hAct.bd_add,
      hAct.yl_add_left, Finset.sum_add_distrib]; abel

/-- Definitional equality for `cohomT2`. -/
theorem cohomT2_def :
    (cohomT2 hAct eAdd hd eMul :
      (Fin n → I) × (Fin s → Fin n → I) → (Fin s → Fin n → I)) =
      fun x j i ↦ cohomT2 hAct eAdd hd eMul x j i := by rfl

@[simp, grind =]
theorem cohomT2_apply (x : (Fin n → I) × (Fin s → Fin n → I)) (j : Fin s) (i : Fin n) :
    cohomT2 hAct eAdd hd eMul x j i =
      ∑ ℓ ∈ Finset.range (r j),
        bd (mulBasis eMul j ^ (r j - 1 - ℓ))
          (f1Induced eAdd hd eMul x.1 x.2 j (sigma (mulBasis eMul j ^ ℓ) (addBasis eAdd i))) +
      ∑ ℓ ∈ Finset.Ico 1 (r j),
        yl (bd (mulBasis eMul j ^ ℓ)
            (f1Induced eAdd hd eMul x.1 x.2 j (mulShift (mulBasis eMul j) ℓ)))
          (addBasis eAdd i) -
      ∑ ℓ ∈ Finset.Ico 1 (r j),
        yl (bd (mulBasis eMul j ^ (ℓ + 1))
            ((stdSymmCocycleOn eAdd hd x.1).1.1 (mulBasis eMul j, mulShift (mulBasis eMul j) ℓ)))
          (addBasis eAdd i) := by rfl

/-- Additive homomorphism $T_3 : I^n \oplus I^{sn} \to I^{\binom{s}{2} \cdot n}$ encoding the
multiplicative commutativity relations `[2.22]`. -/
def cohomT3 :
    (Fin n → I) × (Fin s → Fin n → I) →+ ({q : Fin s × Fin s // q.1 < q.2} → Fin n → I) :=
  AddMonoidHom.mk' (fun x q k ↦
    fMagmaF bd yl eAdd hd eMul x.1 x.2 (.of q.1.2) (.of q.1.1) (addBasis eAdd k) -
      fMagmaF bd yl eAdd hd eMul x.1 x.2 (.of q.1.1) (.of q.1.2) (addBasis eAdd k)) fun p q ↦ by
    ext idx k
    have hf1 : ∀ (j : Fin s) (m : H), f1Induced eAdd hd eMul (p + q).1 (p + q).2 j m =
        f1Induced eAdd hd eMul p.1 p.2 j m + f1Induced eAdd hd eMul q.1 q.2 j m := fun j m ↦ by
      rw [f1Induced_apply, f1Induced_apply, f1Induced_apply]
      exact map_add (quasiLinearEval eAdd hd (mulBasis eMul j) m) (p.1, p.2 j) (q.1, q.2 j)
    simp only [Pi.add_apply, fMagmaF_apply, fMagma_of, piY_of]
    simp_rw [hf1]
    simp only [Prod.fst_add, map_add, AddSubgroup.coe_add, Pi.add_apply, hAct.bd_add,
      hAct.yl_add_left]; abel

/-- Definitional equality for `cohomT3`. -/
theorem cohomT3_def :
    (cohomT3 hAct eAdd hd eMul :
      (Fin n → I) × (Fin s → Fin n → I) → ({q : Fin s × Fin s // q.1 < q.2} → Fin n → I)) =
      fun x q k ↦ cohomT3 hAct eAdd hd eMul x q k := by rfl

@[simp, grind =]
theorem cohomT3_apply (x : (Fin n → I) × (Fin s → Fin n → I))
    (q : {q : Fin s × Fin s // q.1 < q.2}) (k : Fin n) :
    cohomT3 hAct eAdd hd eMul x q k =
      fMagmaF bd yl eAdd hd eMul x.1 x.2 (.of q.1.2) (.of q.1.1) (addBasis eAdd k) -
        fMagmaF bd yl eAdd hd eMul x.1 x.2 (.of q.1.1) (.of q.1.2) (addBasis eAdd k) := by rfl

end CohomTDomain

/-- Coboundary homomorphism $S : I^n \to I^n \oplus I^{sn}$ (`\label{calculo de la homo B'}`, with
Erratum 1 repaired to $a_j \blackdiamond t_k$). -/
def cohomS (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) :
    (Fin n → I) →+ (Fin n → I) × (Fin s → Fin n → I) :=
  AddMonoidHom.mk' (fun t₀ ↦
    (fun i ↦ d i • t₀ i,
     fun j i ↦
       -∑ k : Fin n,
           (eAdd.symm (sigma (mulBasis eMul j) (addBasis eAdd i)) k).val • t₀ k +
         bd (mulBasis eMul j) (t₀ i) +
         ∑ k : Fin n,
           (eAdd.symm (mulBasis eMul j) k).val •
             yl (bd (mulBasis eMul j) (t₀ k)) (sigma (mulBasis eMul j) (addBasis eAdd i))))
    fun u v ↦ Prod.ext (funext fun i ↦ smul_add (d i) (u i) (v i)) <| funext fun j ↦
      funext fun i ↦ by
        simp only [Prod.snd_add, Pi.add_apply, smul_add, Finset.sum_add_distrib, hAct.bd_add,
          hAct.yl_add_left]; abel

/-- Definitional equality for `cohomS`. -/
theorem cohomS_def (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) :
    (cohomS hAct eAdd eMul : (Fin n → I) → (Fin n → I) × (Fin s → Fin n → I)) =
      fun t₀ ↦ cohomS hAct eAdd eMul t₀ := by rfl

@[simp, grind =]
theorem cohomS_apply_fst (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (t₀ : Fin n → I) (i : Fin n) :
    (cohomS hAct eAdd eMul t₀).1 i = d i • t₀ i := by rfl

@[simp, grind =]
theorem cohomS_apply_snd (hAct : LeftBrace.IsExtensionAction H I bd yl)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (t₀ : Fin n → I) (j : Fin s) (i : Fin n) :
    (cohomS hAct eAdd eMul t₀).2 j i =
      -∑ k : Fin n,
          (eAdd.symm (sigma (mulBasis eMul j) (addBasis eAdd i)) k).val • t₀ k +
        bd (mulBasis eMul j) (t₀ i) +
        ∑ k : Fin n,
          (eAdd.symm (mulBasis eMul j) k).val •
            yl (bd (mulBasis eMul j) (t₀ k)) (sigma (mulBasis eMul j) (addBasis eAdd i)) := by rfl

/-- Remark `\label{T2, T3 y S cuando Ylef=0}` ($T_2$ when $\Yleft = 0$): `cohomT2` reduces to the
first sum over $\ell \in \{0, \dots, r_j - 1\}$. -/
theorem cohomT2_zero_apply (hAct : LeftBrace.IsExtensionAction H I bd 0)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (x : (Fin n → I) × (Fin s → Fin n → I)) (j : Fin s) (i : Fin n) :
    cohomT2 hAct eAdd hd eMul x j i =
      ∑ ℓ ∈ Finset.range (r j),
        bd (mulBasis eMul j ^ (r j - 1 - ℓ))
          (f1Induced eAdd hd eMul x.1 x.2 j (sigma (mulBasis eMul j ^ ℓ) (addBasis eAdd i))) := by
  rw [cohomT2_apply]; simp

/-- Remark `\label{T2, T3 y S cuando Ylef=0}` ($T_3$ when $\Yleft = 0$): `cohomT3` simplifies to
$f_1(a_{q_1}, a_{q_2} \cdot e_k) + a_{q_1} \blackdiamond f_1(a_{q_2}, e_k) -
f_1(a_{q_2}, a_{q_1} \cdot e_k) - a_{q_2} \blackdiamond f_1(a_{q_1}, e_k)$. -/
theorem cohomT3_zero_apply (hAct : LeftBrace.IsExtensionAction H I bd 0)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
    (x : (Fin n → I) × (Fin s → Fin n → I)) (q : {q : Fin s × Fin s // q.1 < q.2}) (k : Fin n) :
    cohomT3 hAct eAdd hd eMul x q k =
      f1Induced eAdd hd eMul x.1 x.2 q.1.1 (sigma (mulBasis eMul q.1.2) (addBasis eAdd k)) +
        bd (mulBasis eMul q.1.1) (f1Induced eAdd hd eMul x.1 x.2 q.1.2 (addBasis eAdd k)) -
        f1Induced eAdd hd eMul x.1 x.2 q.1.2 (sigma (mulBasis eMul q.1.1) (addBasis eAdd k)) -
        bd (mulBasis eMul q.1.2) (f1Induced eAdd hd eMul x.1 x.2 q.1.1 (addBasis eAdd k)) := by
  rw [cohomT3_apply, fMagmaF_apply, fMagmaF_apply]
  simp only [fMagma_of, piY_of, Pi.zero_apply, add_zero, sub_zero]; abel

/-- Remark `\label{T2, T3 y S cuando Ylef=0}` ($S$ when $\Yleft = 0$): `cohomS` drops the third
sum. -/
theorem cohomS_zero_apply (hAct : LeftBrace.IsExtensionAction H I bd 0)
    (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H)
    (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H) (t₀ : Fin n → I) :
    cohomS hAct eAdd eMul t₀ =
      (fun i ↦ d i • t₀ i,
       fun j i ↦
         -∑ k : Fin n,
             (eAdd.symm (sigma (mulBasis eMul j) (addBasis eAdd i)) k).val • t₀ k +
           bd (mulBasis eMul j) (t₀ i)) := by
  ext i
  · rfl
  · rename_i j; rw [cohomS_apply_snd]; simp

section CohomLinearMaps

variable (hAct : LeftBrace.IsExtensionAction H I bd yl)
variable (eAdd : (∀ i : Fin n, ZMod (d i)) ≃+ H) (hd : ∀ i, 2 ≤ d i)
variable (eMul : (∀ j : Fin s, Multiplicative (ZMod (r j))) ≃* H)
include hAct

/-- Generator evaluation $(\gamma, (j, i) \mapsto f(a_j, e_i))$ of any total $2$-cocycle
$(\alpha_\gamma, -f)$ lies in $\ker T_1 \cap \ker T_2 \cap \ker T_3$. -/
theorem cocycle_generator_data_mem_ker {γ : Fin n → I} {f : AddGroup.pointedTwoCochains H I}
    (hcoc : ((stdSymmCocycleOn eAdd hd γ).1, -f) ∈ twoCocycles hAct) :
    (γ, fun j i ↦ f.1 (mulBasis eMul j, addBasis eAdd i)) ∈
      (cohomT1 hAct eAdd hd eMul).ker ⊓ (cohomT2 hAct eAdd hd eMul).ker ⊓
        (cohomT3 hAct eAdd hd eMul).ker := by
  obtain ⟨haql, hhor⟩ := (stdSymmCocycleOn_pair_neg_mem_twoCocycles_iff hAct eAdd hd γ f).mp hcoc
  have hfeval : ∀ (j : Fin s) (m : H), f.1 (mulBasis eMul j, m) =
      f1Induced eAdd hd eMul γ (fun j' i' ↦ f.1 (mulBasis eMul j', addBasis eAdd i')) j m :=
    fun j m ↦ (f1Induced_apply eAdd hd eMul γ _ j m).symm ▸
      isAlphaQuasiLinear_apply_eq_quasiLinearEval hAct eAdd hd haql (mulBasis eMul j) m
  have hmul_eq := isHorizontalCocycleCond_iff_mul.mp hhor
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext j i; rw [cohomT1_apply, Pi.zero_apply, Pi.zero_apply]
    exact isAlphaQuasiLinear_d_nsmul_addBasis_eq_zero hAct eAdd hd haql (mulBasis eMul j) i
  · ext j i; rw [cohomT2_apply, Pi.zero_apply, Pi.zero_apply]
    have hord := mem_twoCocycles_mulBasis_order_eq eAdd hd eMul hcoc j (addBasis eAdd i)
    simp_rw [hfeval j] at hord; exact hord
  · ext q k; rw [cohomT3_apply, Pi.zero_apply, Pi.zero_apply, fMagmaF_apply, fMagmaF_apply]
    simp only [fMagma_of, piY_of, ← hfeval]
    rw [← hmul_eq (mulBasis eMul q.1.2) (mulBasis eMul q.1.1) (addBasis eAdd k),
      ← hmul_eq (mulBasis eMul q.1.1) (mulBasis eMul q.1.2) (addBasis eAdd k),
      mul_comm_of_eMul eMul (mulBasis eMul q.1.2) (mulBasis eMul q.1.1), sub_self]

/-- Inclusion $\mathrm{im}\,S \le \ker T_1 \cap \ker T_2 \cap \ker T_3$. -/
theorem cohomS_range_le :
    (cohomS hAct eAdd eMul).range ≤
      (cohomT1 hAct eAdd hd eMul).ker ⊓ (cohomT2 hAct eAdd hd eMul).ker ⊓
        (cohomT3 hAct eAdd hd eMul).ker := by
  rintro _ ⟨t₀, rfl⟩
  let t := oneCochainFromBasis eAdd t₀
  let γ : Fin n → I := fun i ↦ d i • t₀ i
  have ht1 : AddGroup.trivialCoboundary₁ToSymm H I t = (stdSymmCocycleOn eAdd hd γ).1 :=
    trivialCoboundary₁_oneCochainFromBasis eAdd hd fun _ ↦ rfl
  have hcoc : ((stdSymmCocycleOn eAdd hd γ).1, -(-dhD11 hAct t)) ∈ twoCocycles hAct := by
    rw [neg_neg, ← ht1]; exact totalDiff₁_mem_twoCocycles hAct t
  have hS : cohomS hAct eAdd eMul t₀ =
      (γ, fun j i ↦ (-dhD11 hAct t).1 (mulBasis eMul j, addBasis eAdd i)) := by
    refine Prod.ext rfl (funext fun j ↦ funext fun i ↦ ?_)
    dsimp only; rw [cohomS_apply_snd, neg_dhD11_oneCochainFromBasis_apply hAct eAdd hd eMul]
  rw [hS]; exact cocycle_generator_data_mem_ker hAct eAdd hd eMul hcoc

private lemma unpack_mem_ker_T1_T2_T3 {x : (Fin n → I) × (Fin s → Fin n → I)}
    (hx : x ∈ (cohomT1 hAct eAdd hd eMul).ker ⊓ (cohomT2 hAct eAdd hd eMul).ker ⊓
      (cohomT3 hAct eAdd hd eMul).ker) :
    (∀ (j : Fin s) (i : Fin n),
      d i • x.2 j i + ∑ k ∈ Finset.Ico 1 (d i),
        (stdSymmCocycleOn eAdd hd x.1).1.1
          (sigma (mulBasis eMul j) (addBasis eAdd i),
            k • sigma (mulBasis eMul j) (addBasis eAdd i)) -
        bd (mulBasis eMul j) (x.1 i) = 0) ∧
    (∀ (i : Fin n) (j k : Fin s),
      fMagmaF bd yl eAdd hd eMul x.1 x.2 (.of j) (.of k) (addBasis eAdd i) =
        fMagmaF bd yl eAdd hd eMul x.1 x.2 (.of k) (.of j) (addBasis eAdd i)) ∧
    (∀ (i : Fin n) (j : Fin s),
      ∑ ℓ ∈ Finset.range (r j),
        bd (mulBasis eMul j ^ (r j - 1 - ℓ))
          (f1Induced eAdd hd eMul x.1 x.2 j (sigma (mulBasis eMul j ^ ℓ) (addBasis eAdd i))) +
      ∑ ℓ ∈ Finset.Ico 1 (r j),
        yl (bd (mulBasis eMul j ^ ℓ)
            (f1Induced eAdd hd eMul x.1 x.2 j (mulShift (mulBasis eMul j) ℓ)))
          (addBasis eAdd i) -
      ∑ ℓ ∈ Finset.Ico 1 (r j),
        yl (bd (mulBasis eMul j ^ (ℓ + 1))
            ((stdSymmCocycleOn eAdd hd x.1).1.1 (mulBasis eMul j, mulShift (mulBasis eMul j) ℓ)))
          (addBasis eAdd i) = 0) := by
  refine ⟨fun j i ↦ congrFun (congrFun hx.1.1 j) i, fun i j k ↦ ?_,
    fun i j ↦ congrFun (congrFun hx.1.2 j) i⟩
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · exact (sub_eq_zero.mp (congrFun (congrFun hx.2 ⟨(j, k), hjk⟩) i)).symm
  · rfl
  · exact sub_eq_zero.mp (congrFun (congrFun hx.2 ⟨(k, j), hkj⟩) i)

/-- Linear cocycle construction map $T : \ker T_1 \cap \ker T_2 \cap \ker T_3 \to Z^2$ sending
$(\gamma, \mathfrak{f})$ to $(\alpha_\gamma, -f_{\mathfrak{f}, \gamma})$. -/
def cohomDataToTwoCocycle (hr : ∀ j, 1 ≤ r j) :
    ↥((cohomT1 hAct eAdd hd eMul).ker ⊓ (cohomT2 hAct eAdd hd eMul).ker ⊓
      (cohomT3 hAct eAdd hd eMul).ker) →+ twoCocycles hAct :=
  have hmem : ∀ x : ↥((cohomT1 hAct eAdd hd eMul).ker ⊓ (cohomT2 hAct eAdd hd eMul).ker ⊓
      (cohomT3 hAct eAdd hd eMul).ker),
      ((stdSymmCocycleOn eAdd hd x.1.1).1, -fConstructed hAct eAdd hd eMul x.1.1 x.1.2) ∈
        twoCocycles hAct := fun x ↦ by
    obtain ⟨hT1, hcomm, hord⟩ := unpack_mem_ker_T1_T2_T3 hAct eAdd hd eMul x.2
    exact stdSymmCocycleOn_pair_neg_fConstructed_mem_twoCocycles hAct eAdd hd eMul hT1 hr hcomm hord
  have heval : ∀ (x : ↥((cohomT1 hAct eAdd hd eMul).ker ⊓ (cohomT2 hAct eAdd hd eMul).ker ⊓
      (cohomT3 hAct eAdd hd eMul).ker)) (h l : H),
      (fConstructed hAct eAdd hd eMul x.1.1 x.1.2).1 (h, l) =
        ppal1Eval hAct eAdd hd eMul h l x.1 := fun x h l ↦ by
    obtain ⟨hT1, hcomm, hord⟩ := unpack_mem_ker_T1_T2_T3 hAct eAdd hd eMul x.2
    rw [mem_twoCocycles_eq_ppal1Eval eAdd hd eMul hr (hmem x) h l]
    have hbasis : (fun j i ↦ (fConstructed hAct eAdd hd eMul x.1.1 x.1.2).1
        (mulBasis eMul j, addBasis eAdd i)) = x.1.2 :=
      funext fun j ↦ funext fun i ↦
        fConstructed_mulBasis_addBasis hAct eAdd hd eMul hT1 hr hcomm hord j i
    rw [hbasis]
  AddMonoidHom.mk' (fun x ↦ ⟨((stdSymmCocycleOn eAdd hd x.1.1).1,
      -fConstructed hAct eAdd hd eMul x.1.1 x.1.2), hmem x⟩) fun x y ↦ by
    apply Subtype.ext; apply Prod.ext
    · change (stdSymmCocycleOn eAdd hd (x.1.1 + y.1.1)).1 =
        (stdSymmCocycleOn eAdd hd x.1.1).1 + (stdSymmCocycleOn eAdd hd y.1.1).1
      rw [map_add]; rfl
    · apply Subtype.ext; ext ⟨h, l⟩
      change -(fConstructed hAct eAdd hd eMul (x + y).1.1 (x + y).1.2).1 (h, l) =
        -(fConstructed hAct eAdd hd eMul x.1.1 x.1.2).1 (h, l) +
          -(fConstructed hAct eAdd hd eMul y.1.1 y.1.2).1 (h, l)
      rw [heval (x + y) h l, heval x h l, heval y h l]
      change -ppal1Eval hAct eAdd hd eMul h l (x.1 + y.1) = _
      rw [map_add]; abel

/-- Definitional equality for `cohomDataToTwoCocycle` on underlying degree-$2$ cochains. -/
theorem cohomDataToTwoCocycle_def (hr : ∀ j, 1 ≤ r j)
    (x : ↥((cohomT1 hAct eAdd hd eMul).ker ⊓ (cohomT2 hAct eAdd hd eMul).ker ⊓
      (cohomT3 hAct eAdd hd eMul).ker)) :
    (cohomDataToTwoCocycle hAct eAdd hd eMul hr x).1 =
      ((stdSymmCocycleOn eAdd hd x.1.1).1, -fConstructed hAct eAdd hd eMul x.1.1 x.1.2) := by rfl

@[simp, grind =]
theorem cohomDataToTwoCocycle_apply_fst (hr : ∀ j, 1 ≤ r j)
    (x : ↥((cohomT1 hAct eAdd hd eMul).ker ⊓ (cohomT2 hAct eAdd hd eMul).ker ⊓
      (cohomT3 hAct eAdd hd eMul).ker)) :
    (cohomDataToTwoCocycle hAct eAdd hd eMul hr x).1.1 = (stdSymmCocycleOn eAdd hd x.1.1).1 := by
  rfl

@[simp, grind =]
theorem cohomDataToTwoCocycle_apply_snd (hr : ∀ j, 1 ≤ r j)
    (x : ↥((cohomT1 hAct eAdd hd eMul).ker ⊓ (cohomT2 hAct eAdd hd eMul).ker ⊓
      (cohomT3 hAct eAdd hd eMul).ker)) :
    (cohomDataToTwoCocycle hAct eAdd hd eMul hr x).1.2 =
      -fConstructed hAct eAdd hd eMul x.1.1 x.1.2 := by rfl

/-- Corollary `\label{calculo de la homo B'}`: explicit additive group isomorphism
$$\overline{T} : \frac{\ker T_1 \cap \ker T_2 \cap \ker T_3}{\mathrm{im}\,S} \simeq_+
\mathrm{Ho}^2_{\blackdiamond, \Yleft}(H, I).$$ -/
noncomputable def cohomologyDataEquiv (hr : ∀ j, 1 ≤ r j) :
    (↥((cohomT1 hAct eAdd hd eMul).ker ⊓ (cohomT2 hAct eAdd hd eMul).ker ⊓
      (cohomT3 hAct eAdd hd eMul).ker) ⧸
      (cohomS hAct eAdd eMul).range.addSubgroupOf
        ((cohomT1 hAct eAdd hd eMul).ker ⊓ (cohomT2 hAct eAdd hd eMul).ker ⊓
          (cohomT3 hAct eAdd hd eMul).ker)) ≃+ CohomologyH2 hAct := by
  let K := (cohomT1 hAct eAdd hd eMul).ker ⊓ (cohomT2 hAct eAdd hd eMul).ker ⊓
    (cohomT3 hAct eAdd hd eMul).ker
  let B := (cohomS hAct eAdd eMul).range.addSubgroupOf K
  have hcob_iff : ∀ x : K,
      CohomologyH2.mk (cohomDataToTwoCocycle hAct eAdd hd eMul hr x) = 0 ↔ x ∈ B := fun x ↦ by
    obtain ⟨hT1, hcomm, hord⟩ := unpack_mem_ker_T1_T2_T3 hAct eAdd hd eMul x.2
    have hcoc := (cohomDataToTwoCocycle hAct eAdd hd eMul hr x).2
    have hbasis : ∀ (j : Fin s) (i : Fin n),
        (fConstructed hAct eAdd hd eMul x.1.1 x.1.2).1 (mulBasis eMul j, addBasis eAdd i) =
          x.1.2 j i :=
      fConstructed_mulBasis_addBasis hAct eAdd hd eMul hT1 hr hcomm hord
    change CohomologyH2.mk ⟨((stdSymmCocycleOn eAdd hd x.1.1).1,
      -fConstructed hAct eAdd hd eMul x.1.1 x.1.2), hcoc⟩ = 0 ↔ x.1 ∈ (cohomS hAct eAdd eMul).range
    rw [CohomologyH2.mk_stdSymmCocycleOn_eq_zero_iff hAct eAdd hd eMul hr hcoc]
    simp_rw [hbasis]
    refine ⟨fun ⟨t₀, h1, h2⟩ ↦ ⟨t₀, Prod.ext (funext h1) (funext fun j ↦ funext fun i ↦
      (h2 j i).symm)⟩, fun ⟨t₀, ht₀⟩ ↦ ⟨t₀, fun i ↦ congrFun (congrArg Prod.fst ht₀) i,
      fun j i ↦ (congrFun (congrFun (congrArg Prod.snd ht₀) j) i).symm⟩⟩
  let φ : (K ⧸ B) →+ CohomologyH2 hAct :=
    QuotientAddGroup.lift B ((CohomologyH2.mk (hAct := hAct)).comp
      (cohomDataToTwoCocycle hAct eAdd hd eMul hr)) fun x hx ↦ (hcob_iff x).mpr hx
  refine AddEquiv.ofBijective φ ⟨?_, ?_⟩
  · rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact (QuotientAddGroup.eq_zero_iff x).mpr ((hcob_iff x).mp hq)
  · intro c
    obtain ⟨γ, f, hcoc, rfl⟩ := CohomologyH2.exists_mk_eq_stdSymmCocycleOn hAct eAdd hd c
    let f11 : Fin s → Fin n → I := fun j i ↦ f.1 (mulBasis eMul j, addBasis eAdd i)
    have hxK : (γ, f11) ∈ K := cocycle_generator_data_mem_ker hAct eAdd hd eMul hcoc
    obtain ⟨hT1, hcomm, hord⟩ := unpack_mem_ker_T1_T2_T3 hAct eAdd hd eMul hxK
    refine ⟨QuotientAddGroup.mk ⟨(γ, f11), hxK⟩, ?_⟩
    change CohomologyH2.mk (cohomDataToTwoCocycle hAct eAdd hd eMul hr ⟨(γ, f11), hxK⟩) =
      CohomologyH2.mk ⟨((stdSymmCocycleOn eAdd hd γ).1, -f), hcoc⟩
    congr 1; apply Subtype.ext
    refine Prod.ext (cohomDataToTwoCocycle_apply_fst hAct eAdd hd eMul hr ⟨(γ, f11), hxK⟩) ?_
    rw [cohomDataToTwoCocycle_apply_snd]; congr 1
    exact mem_twoCocycles_eq_of_mulBasis_addBasis eAdd hd eMul hr
      (cohomDataToTwoCocycle hAct eAdd hd eMul hr ⟨(γ, f11), hxK⟩).2 hcoc
      (fConstructed_mulBasis_addBasis hAct eAdd hd eMul hT1 hr hcomm hord)

@[simp, grind =]
theorem cohomologyDataEquiv_mk (hr : ∀ j, 1 ≤ r j)
    (x : ↥((cohomT1 hAct eAdd hd eMul).ker ⊓ (cohomT2 hAct eAdd hd eMul).ker ⊓
      (cohomT3 hAct eAdd hd eMul).ker)) :
    cohomologyDataEquiv hAct eAdd hd eMul hr (QuotientAddGroup.mk x) =
      CohomologyH2.mk (cohomDataToTwoCocycle hAct eAdd hd eMul hr x) := by rfl

@[simp, grind =]
theorem cohomologyDataEquiv_symm_mk_stdSymmCocycleOn (hr : ∀ j, 1 ≤ r j)
    (γ : Fin n → I) (f : AddGroup.pointedTwoCochains H I)
    (hcoc : ((stdSymmCocycleOn eAdd hd γ).1, -f) ∈ twoCocycles hAct) :
    (cohomologyDataEquiv hAct eAdd hd eMul hr).symm
        (CohomologyH2.mk ⟨((stdSymmCocycleOn eAdd hd γ).1, -f), hcoc⟩) =
      QuotientAddGroup.mk ⟨(γ, fun j i ↦ f.1 (mulBasis eMul j, addBasis eAdd i)),
        cocycle_generator_data_mem_ker hAct eAdd hd eMul hcoc⟩ := by
  let x : ↥((cohomT1 hAct eAdd hd eMul).ker ⊓ (cohomT2 hAct eAdd hd eMul).ker ⊓
      (cohomT3 hAct eAdd hd eMul).ker) :=
    ⟨(γ, fun j i ↦ f.1 (mulBasis eMul j, addBasis eAdd i)),
      cocycle_generator_data_mem_ker hAct eAdd hd eMul hcoc⟩
  apply (cohomologyDataEquiv hAct eAdd hd eMul hr).injective
  rw [AddEquiv.apply_symm_apply, cohomologyDataEquiv_mk]
  obtain ⟨hT1, hcomm, hord⟩ := unpack_mem_ker_T1_T2_T3 hAct eAdd hd eMul x.2
  congr 1; apply Subtype.ext; apply Prod.ext
  · change (stdSymmCocycleOn eAdd hd x.1.1).1 =
      (cohomDataToTwoCocycle hAct eAdd hd eMul hr x).1.1
    exact (cohomDataToTwoCocycle_apply_fst hAct eAdd hd eMul hr x).symm
  · change -f = (cohomDataToTwoCocycle hAct eAdd hd eMul hr x).1.2
    rw [cohomDataToTwoCocycle_apply_snd]; congr 1
    exact (mem_twoCocycles_eq_of_mulBasis_addBasis eAdd hd eMul hr
      (cohomDataToTwoCocycle hAct eAdd hd eMul hr x).2 hcoc
      (fConstructed_mulBasis_addBasis hAct eAdd hd eMul hT1 hr hcomm hord)).symm

end CohomLinearMaps

end CoboundaryAndCohomology

section Witnesses

/-- Positive non-vacuity witness: on nontrivial carriers $H =
\mathrm{TrivialLeftBrace}(\mathbb{Z}/2\mathbb{Z})$ and $I = \mathbb{Z}/2\mathbb{Z}$, a generator
datum in $\ker T_1 \cap \ker T_2 \cap \ker T_3 \setminus \mathrm{im}\,S$ defines a nonzero class in
`CohomologyH2 hAct` via `cohomologyDataEquiv`, with both $\alpha_\gamma \ne 0$ and
`fConstructed` $\ne 0$. -/
theorem exists_nontrivial_cohomologyDataEquiv :
    ∃ (H I : Type) (instH : LeftBrace H) (instI : AddCommGroup I)
      (bd : H → I → I) (yl : I → H → I)
      (hAct : @LeftBrace.IsExtensionAction H I instH instI bd yl)
      (eAdd : (Fin 1 → ZMod 2) ≃+ H) (hd : ∀ i : Fin 1, 2 ≤ (fun _ ↦ 2) i)
      (eMul : (Fin 1 → Multiplicative (ZMod 2)) ≃* H)
      (hr : ∀ j : Fin 1, 1 ≤ (fun _ ↦ 2) j)
      (x : ↥((cohomT1 hAct eAdd hd eMul).ker ⊓ (cohomT2 hAct eAdd hd eMul).ker ⊓
        (cohomT3 hAct eAdd hd eMul).ker)),
      Nontrivial H ∧ Nontrivial I ∧
        (stdSymmCocycleOn eAdd hd x.1.1).1 ≠ 0 ∧
        fConstructed hAct eAdd hd eMul x.1.1 x.1.2 ≠ 0 ∧
        cohomologyDataEquiv hAct eAdd hd eMul hr (QuotientAddGroup.mk x) ≠ 0 := by
  let H := TrivialLeftBrace (ZMod 2)
  have htriv : ∀ a b : H, sigma a b = b :=
    (LeftBrace.isTrivial_iff_forall_sigma_eq H).mp TrivialLeftBrace.isTrivial
  have hAct : LeftBrace.IsExtensionAction H (ZMod 2) (fun _ y ↦ y) 0 :=
    isExtensionAction_zero_iff.mpr ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩
  let eAdd : (Fin 1 → ZMod 2) ≃+ H :=
    { toFun := fun x ↦ TrivialLeftBrace.ofAdd (x 0), invFun := fun h _ ↦ h.toAdd,
      left_inv := fun x ↦ funext fun i ↦ by fin_cases i; rfl,
      right_inv := fun _ ↦ TrivialLeftBrace.ext rfl, map_add' := fun _ _ ↦ rfl }
  let eMul : (Fin 1 → Multiplicative (ZMod 2)) ≃* H :=
    { toFun := fun x ↦ TrivialLeftBrace.ofAdd (Multiplicative.toAdd (x 0)),
      invFun := fun h _ ↦ Multiplicative.ofAdd h.toAdd,
      left_inv := fun x ↦ funext fun i ↦ by fin_cases i; rfl,
      right_inv := fun _ ↦ TrivialLeftBrace.ext rfl, map_mul' := fun _ _ ↦ rfl }
  have hd : ∀ _ : Fin 1, 2 ≤ 2 := fun _ ↦ le_rfl
  have hr : ∀ _ : Fin 1, 1 ≤ 2 := fun _ ↦ by decide
  let γ : Fin 1 → ZMod 2 := fun _ ↦ 1
  let f11 : Fin 1 → Fin 1 → ZMod 2 := fun _ _ ↦ 1
  have hxK : (γ, f11) ∈ (cohomT1 hAct eAdd hd eMul).ker ⊓ (cohomT2 hAct eAdd hd eMul).ker ⊓
      (cohomT3 hAct eAdd hd eMul).ker := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · ext j i; fin_cases j; fin_cases i
      rw [cohomT1_apply, Pi.zero_apply, Pi.zero_apply, show Finset.Ico 1 2 = {1} by decide,
        Finset.sum_singleton, htriv, one_smul, stdSymmCocycleOn_apply]; decide
    · ext j i; fin_cases j; fin_cases i
      rw [cohomT2_zero_apply, Pi.zero_apply, Pi.zero_apply]
      simp only [htriv, f1Induced_addBasis]; decide
    · ext ⟨⟨j, k⟩, hjk⟩ i; fin_cases j; fin_cases k; exact absurd hjk (lt_irrefl _)
  obtain ⟨hT1, hcomm, hord⟩ := unpack_mem_ker_T1_T2_T3 hAct eAdd hd eMul hxK
  have hαne : (stdSymmCocycleOn eAdd hd γ).1 ≠ 0 := fun h0 ↦ by
    have h1 : (stdSymmCocycleOn eAdd hd γ).1.1 (addBasis eAdd 0, addBasis eAdd 0) = 0 :=
      congrFun (congrArg Subtype.val h0) _
    rw [stdSymmCocycleOn_apply] at h1; revert h1; decide
  have hfne : fConstructed hAct eAdd hd eMul γ f11 ≠ 0 := fun h0 ↦ by
    have h1 : (fConstructed hAct eAdd hd eMul γ f11).1 (mulBasis eMul 0, addBasis eAdd 0) = 0 :=
      congrFun (congrArg Subtype.val h0) _
    rw [fConstructed_mulBasis_addBasis hAct eAdd hd eMul hT1 hr hcomm hord] at h1
    revert h1; decide
  have hcne : cohomologyDataEquiv hAct eAdd hd eMul hr (QuotientAddGroup.mk ⟨(γ, f11), hxK⟩) ≠ 0 :=
    fun h0 ↦ by
      have hq := (cohomologyDataEquiv hAct eAdd hd eMul hr).injective
        (h0.trans (map_zero _).symm)
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hq
      obtain ⟨t₀, ht₀⟩ := hq
      have h1 := congrFun (congrArg Prod.fst ht₀) 0
      rw [cohomS_apply_fst] at h1
      change 2 • t₀ 0 = 1 at h1
      generalize t₀ 0 = u at h1
      fin_cases u <;> revert h1 <;> decide
  exact ⟨H, ZMod 2, inferInstance, inferInstance, fun _ y ↦ y, 0, hAct, eAdd, hd, eMul, hr,
    ⟨(γ, f11), hxK⟩, TrivialLeftBrace.instNontrivial, ⟨⟨0, 1, by decide⟩⟩, hαne, hfne, hcne⟩

private abbrev kleinBd (h : TrivialLeftBrace (Fin 2 → ZMod 2)) (v : ZMod 2 × ZMod 2) :
    ZMod 2 × ZMod 2 :=
  if h.toAdd 0 = 0 then v else (v.2, v.1)

private abbrev kleinEAdd : (Fin 2 → ZMod 2) ≃+ TrivialLeftBrace (Fin 2 → ZMod 2) where
  toFun := TrivialLeftBrace.ofAdd
  invFun := TrivialLeftBrace.toAdd
  left_inv _ := rfl
  right_inv _ := TrivialLeftBrace.ext rfl
  map_add' _ _ := rfl

private abbrev kleinEMul :
    (Fin 2 → Multiplicative (ZMod 2)) ≃* TrivialLeftBrace (Fin 2 → ZMod 2) where
  toFun x := TrivialLeftBrace.ofAdd (fun j ↦ Multiplicative.toAdd (x j))
  invFun h j := Multiplicative.ofAdd (h.toAdd j)
  left_inv _ := rfl
  right_inv _ := TrivialLeftBrace.ext rfl
  map_mul' _ _ := rfl

private lemma kleinIsExtensionAction :
    LeftBrace.IsExtensionAction
      (TrivialLeftBrace (Fin 2 → ZMod 2)) (ZMod 2 × ZMod 2) kleinBd 0 := by
  rw [isExtensionAction_zero_iff]
  refine ⟨fun l h y ↦ ?_, fun h y z ↦ ?_, fun _ ↦ rfl⟩
  · dsimp only [kleinBd]
    change (if (l.toAdd + h.toAdd) 0 = 0 then y else (y.2, y.1)) = _
    rw [Pi.add_apply]; generalize l.toAdd 0 = a; generalize h.toAdd 0 = b
    rcases y with ⟨y₁, y₂⟩; fin_cases a <;> fin_cases b <;> rfl
  · dsimp only [kleinBd]; split_ifs <;> rfl

private lemma klein_zero_mem_ker_T1 (hd : ∀ _ : Fin 2, 2 ≤ 2)
    (f11 : Fin 2 → Fin 2 → ZMod 2 × ZMod 2) :
    ((0 : Fin 2 → ZMod 2 × ZMod 2), f11) ∈
      (cohomT1 kleinIsExtensionAction kleinEAdd hd kleinEMul).ker := by
  refine funext fun j ↦ funext fun i ↦ ?_
  rw [cohomT1_apply, map_zero, AddSubgroup.coe_zero, AddSubgroup.coe_zero]
  dsimp only [Pi.zero_apply]
  rw [Finset.sum_const_zero, kleinIsExtensionAction.bd_zero_right, add_zero, sub_zero]
  rcases f11 j i with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

/-- Separation witness ($\ker T_1 \not\le \ker T_2$): on nontrivial carriers, some datum lies in
`ker cohomT1` (`f1Magma` factors through $H$) while failing `ker cohomT2` (`fMagma` does not factor
through $H \times H$). -/
theorem exists_nontrivial_mem_ker_cohomT1_not_ker_cohomT2 :
    ∃ (H I : Type) (instH : LeftBrace H) (instI : AddCommGroup I)
      (bd : H → I → I) (yl : I → H → I)
      (hAct : @LeftBrace.IsExtensionAction H I instH instI bd yl)
      (eAdd : (Fin 2 → ZMod 2) ≃+ H) (hd : ∀ i : Fin 2, 2 ≤ (fun _ ↦ 2) i)
      (eMul : (Fin 2 → Multiplicative (ZMod 2)) ≃* H)
      (x : (Fin 2 → I) × (Fin 2 → Fin 2 → I)),
      Nontrivial H ∧ Nontrivial I ∧
        x ∈ (cohomT1 hAct eAdd hd eMul).ker ∧
        x ∉ (cohomT2 hAct eAdd hd eMul).ker := by
  have htriv : ∀ a b : TrivialLeftBrace (Fin 2 → ZMod 2), sigma a b = b :=
    (LeftBrace.isTrivial_iff_forall_sigma_eq _).mp TrivialLeftBrace.isTrivial
  have hd : ∀ _ : Fin 2, 2 ≤ 2 := fun _ ↦ le_rfl
  let f11 : Fin 2 → Fin 2 → ZMod 2 × ZMod 2 :=
    fun j i ↦ if j = 0 ∧ i = 0 then (1, 0) else (0, 0)
  have h2 : ((0 : Fin 2 → ZMod 2 × ZMod 2), f11) ∉
      (cohomT2 kleinIsExtensionAction kleinEAdd hd kleinEMul).ker := fun hmem ↦ by
    have h0 := congrFun (congrFun hmem 0) 0
    rw [cohomT2_zero_apply] at h0
    simp only [htriv, f1Induced_addBasis, Pi.zero_apply] at h0
    revert h0; decide
  exact ⟨TrivialLeftBrace (Fin 2 → ZMod 2), ZMod 2 × ZMod 2, inferInstance, inferInstance,
    kleinBd, 0, kleinIsExtensionAction, kleinEAdd, hd, kleinEMul, (0, f11),
    TrivialLeftBrace.instNontrivial, ⟨⟨(0, 0), (1, 0), by decide⟩⟩,
    klein_zero_mem_ker_T1 hd f11, h2⟩

/-- Separation witness ($\ker T_1 \cap \ker T_2 \not\le \ker T_3$): on nontrivial carriers, some
datum lies in `ker cohomT1 ⊓ ker cohomT2` while failing `ker cohomT3`. -/
theorem exists_nontrivial_mem_ker_cohomT1_cohomT2_not_ker_cohomT3 :
    ∃ (H I : Type) (instH : LeftBrace H) (instI : AddCommGroup I)
      (bd : H → I → I) (yl : I → H → I)
      (hAct : @LeftBrace.IsExtensionAction H I instH instI bd yl)
      (eAdd : (Fin 2 → ZMod 2) ≃+ H) (hd : ∀ i : Fin 2, 2 ≤ (fun _ ↦ 2) i)
      (eMul : (Fin 2 → Multiplicative (ZMod 2)) ≃* H)
      (x : (Fin 2 → I) × (Fin 2 → Fin 2 → I)),
      Nontrivial H ∧ Nontrivial I ∧
        x ∈ (cohomT1 hAct eAdd hd eMul).ker ⊓ (cohomT2 hAct eAdd hd eMul).ker ∧
        x ∉ (cohomT3 hAct eAdd hd eMul).ker := by
  have htriv : ∀ a b : TrivialLeftBrace (Fin 2 → ZMod 2), sigma a b = b :=
    (LeftBrace.isTrivial_iff_forall_sigma_eq _).mp TrivialLeftBrace.isTrivial
  have hd : ∀ _ : Fin 2, 2 ≤ 2 := fun _ ↦ le_rfl
  let f11 : Fin 2 → Fin 2 → ZMod 2 × ZMod 2 :=
    fun j i ↦ if j = 1 ∧ i = 0 then (1, 0) else (0, 0)
  have h2 : ((0 : Fin 2 → ZMod 2 × ZMod 2), f11) ∈
      (cohomT2 kleinIsExtensionAction kleinEAdd hd kleinEMul).ker := by
    refine funext fun j ↦ funext fun i ↦ ?_
    rw [cohomT2_zero_apply]
    simp only [htriv, f1Induced_addBasis, Pi.zero_apply]
    fin_cases j <;> fin_cases i <;> decide
  have h3 : ((0 : Fin 2 → ZMod 2 × ZMod 2), f11) ∉
      (cohomT3 kleinIsExtensionAction kleinEAdd hd kleinEMul).ker := fun hmem ↦ by
    have h0 := congrFun (congrFun hmem ⟨(0, 1), by decide⟩) 0
    rw [cohomT3_zero_apply] at h0
    simp only [htriv, f1Induced_addBasis, Pi.zero_apply] at h0
    revert h0; decide
  exact ⟨TrivialLeftBrace (Fin 2 → ZMod 2), ZMod 2 × ZMod 2, inferInstance, inferInstance,
    kleinBd, 0, kleinIsExtensionAction, kleinEAdd, hd, kleinEMul, (0, f11),
    TrivialLeftBrace.instNontrivial, ⟨⟨(0, 0), (1, 0), by decide⟩⟩,
    ⟨klein_zero_mem_ker_T1 hd f11, h2⟩, h3⟩

end Witnesses

end Papers.arxiv_2506_12341
