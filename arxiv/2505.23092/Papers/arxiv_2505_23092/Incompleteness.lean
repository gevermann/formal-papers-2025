module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Grant, Kyle Hambrook, Alex
   Rusterholtz, "L'Hôpital's Rule is Equivalent to the Least Upper Bound Property",
   arXiv:2505.23092 (v1), https://arxiv.org/abs/2505.23092v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Class
public import Papers.arxiv_2505_23092.Defs

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Incompleteness Counterexamples: Archimedean and Non-Archimedean Cases

This module formalizes the core incompleteness constructions of `arXiv:2505.23092v1` over an
arbitrary ordered field `F` equipped with its order topology, proving under standard Lean axioms
that both the Limit of Derivatives Property and Taylor's Theorem with Peano Remainder imply the
Least Upper Bound Property.

Whenever `F` fails to satisfy the Least Upper Bound Property, we construct a function `f : F → F`
with `f 0 = 0` that is locally constant on `F \ {0}` and pinched between two positive linear bounds
`m * |t| ≤ |f t| ≤ M * |t|` for all `t ≠ 0`:

1. **Unified locally-constant linear-pinch mechanism**: Any such `f` is continuous at `0`,
   differentiable with derivative `0` at every `t ≠ 0` (so `lim_{t → 0} f'(t) = 0`), yet fails to
   have derivative `0` at `0`, refuting `LimitOfDerivativesProperty F`. Moreover, its square
   `h(t) = f(t)^2` has derivative `0` everywhere on `F` (including at `0`), hence is twice
   differentiable at `0` with vanishing Taylor polynomial of degree `2`, while
   `h(x) / x^2 ≥ m^2 > 0` for `x ≠ 0`, refuting `TaylorPeanoProperty F` at order `n = 2`.
2. **Incomplete Archimedean case**: Using the canonical order-ring embedding `φ : F →+*o ℝ`,
   incompleteness implies `φ` is not surjective. Choosing `c ∈ ℝ \ Set.range φ`, normalizing
   `c₀ = (c - ⌊c⌋)(1 - 1/2) + 1/2 ∈ (1/2, 1) \ Set.range φ`, and setting `c_n = 2^{-n} c₀`, the
   open sets `I_n = {x ∈ F : c_n < |φ x| < c_{n-1}}` partition `F \ {0}`. Picking `a_n ∈ I_n` and
   setting `f(t) = a_n` on `I_n` (with `f(0) = 0`) yields `(1/2) |t| < |f(t)| < 2 |t|`.
3. **Non-Archimedean case**: Defining the infinitesimal relation `p ≪ q` (`IsInfinitesimalRel`) and
   Archimedean equivalence `p ~ q` (`IsArchimedeanEquiv`, bridged to `ArchimedeanClass.mk`), each
   nonzero equivalence class is open in the order topology. Picking one representative per nonzero
   class and an infinite element `C` with `0 < 1/C ≪ 1 ≪ C` yields `(1/C) |t| ≪ |f(t)| ≪ C |t|`
   and hence `(1/C) |t| < |f(t)| < C |t|` for all `t ≠ 0`.

## Main declarations

* Unified linear-pinch counterexample mechanism:
  `continuousAt_zero_of_abs_le_mul_abs`, `not_hasOrderedDerivAt_zero_of_mul_abs_le`,
  `not_limitOfDerivativesProperty_of_locally_const_pinch`,
  `hasOrderedDerivAt_sq_zero_of_locally_const_pinch`,
  `not_taylorPeanoProperty_of_locally_const_pinch`.
* Incomplete Archimedean ordered fields:
  `strictMono_inducedOrderRingHom_real`, `not_surjective_inducedOrderRingHom_real_of_not_lub`,
  `exists_archCutBase_of_not_lub`, `archCutSeq`, `archPartitionSet`,
  `archPartitionSet_nonempty`, `isOpen_archPartitionSet`, `existsUnique_mem_archPartitionSet`,
  `exists_archimedean_pinch_counterexample`,
  `not_limitOfDerivativesProperty_of_archimedean_not_lub`,
  `not_taylorPeanoProperty_of_archimedean_not_lub`.
* Non-Archimedean ordered fields and Archimedean classes:
  `IsInfinitesimalRel`, `IsArchimedeanEquiv`, `isArchimedeanEquiv_iff_archimedeanClass_mk_eq`,
  `isArchimedeanEquiv_equivalence`, `setOf_isArchimedeanEquiv_zero`,
  `isOpen_archimedeanClass_of_ne_zero`, `exists_infinitesimal_scale_of_not_archimedeanProperty`,
  `exists_nonArchimedean_pinch_counterexample`,
  `not_limitOfDerivativesProperty_of_not_archimedeanProperty`,
  `not_taylorPeanoProperty_of_not_archimedeanProperty`.
* Combined implications `(d) ⇒ (a)` and `(c) ⇒ (a)`:
  `limitOfDerivativesProperty_imp_leastUpperBoundProperty`,
  `taylorPeanoProperty_imp_leastUpperBoundProperty`.

## Source correspondence

* `L_Hopital_2025_05_27.tex`, Section 3, proof of `(d) ⇒ (a)` (lines 218–224 of
  `arXiv:2505.23092v1`): case split into Archimedean and non-Archimedean incomplete ordered fields
  (`limitOfDerivativesProperty_imp_leastUpperBoundProperty`,
  `taylorPeanoProperty_imp_leastUpperBoundProperty`).
* `L_Hopital_2025_05_27.tex`, Section 3, Case 1 (lines 226–268 of `arXiv:2505.23092v1`):
  `archCutSeq`, `archPartitionSet`, `exists_archimedean_pinch_counterexample`,
  `not_limitOfDerivativesProperty_of_archimedean_not_lub`,
  `not_taylorPeanoProperty_of_archimedean_not_lub`.
* `L_Hopital_2025_05_27.tex`, Section 3, Case 2 (lines 271–325 of `arXiv:2505.23092v1`):
  `IsInfinitesimalRel`, `IsArchimedeanEquiv`, `isOpen_archimedeanClass_of_ne_zero`,
  `exists_infinitesimal_scale_of_not_archimedeanProperty`,
  `exists_nonArchimedean_pinch_counterexample`,
  `not_limitOfDerivativesProperty_of_not_archimedeanProperty`,
  `not_taylorPeanoProperty_of_not_archimedeanProperty`.

## Formalization Notes

None in Section 3 (`L_Hopital_2025_05_27.tex`, lines 218–325 of `arXiv:2505.23092v1`). In the
definition of Archimedean equivalence (`IsArchimedeanEquiv`), the zero class `{0}` noted on
line 284 is included explicitly alongside the strict-inequality condition for nonzero elements so
that `IsArchimedeanEquiv` is reflexive at `0` and coincides on all of `F` with equality in
`ArchimedeanClass F`.
-/

public section

namespace Papers.arxiv_2505_23092

/-! ### 1. Unified locally-constant linear-pinch counterexample mechanism -/

section LocallyConstBasic

variable {F : Type*} [Field F] [TopologicalSpace F]

/-- If `f` is locally constant around every `t ≠ 0`, then `HasOrderedDerivAt f 0 t` for `t ≠ 0`. -/
theorem hasOrderedDerivAt_zero_of_locally_const {f : F → F}
    (hloc : ∀ t : F, t ≠ 0 → ∀ᶠ x in nhds t, f x = f t) {t : F} (ht : t ≠ 0) :
    HasOrderedDerivAt f 0 t :=
  hasOrderedDerivAt_of_eventually_const (hloc t ht)

/-- If `f` is locally constant away from `0`, then `f` is differentiable on `nhdsWithin 0 {0}ᶜ`. -/
theorem eventually_orderedDifferentiableAt_of_locally_const {f : F → F}
    (hloc : ∀ t : F, t ≠ 0 → ∀ᶠ x in nhds t, f x = f t) :
    ∀ᶠ t in nhdsWithin (0 : F) {0}ᶜ, OrderedDifferentiableAt f t := by
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hasOrderedDerivAt_zero_of_locally_const hloc ht).orderedDifferentiableAt

end LocallyConstBasic

section PinchMechanism

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [TopologicalSpace F] [OrderTopology F]

/-- If `f 0 = 0` and `|f t| ≤ M * |t|` for all `t ≠ 0`, then `f` is continuous at `0`. -/
theorem continuousAt_zero_of_abs_le_mul_abs {f : F → F} {M : F}
    (hf0 : f 0 = 0) (hub : ∀ t : F, t ≠ 0 → |f t| ≤ M * |t|) :
    ContinuousAt f 0 := by
  rw [continuousAt_iff_tendsto_nhdsWithin_neq, hf0]
  refine tendsto_nhdsWithin_neq_zero_of_abs_le_mul_abs_sub (C := M) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa only [sub_zero] using hub t ht

/-- If `f` is locally constant around every `t ≠ 0`, then `orderedDeriv f t = 0` for `t ≠ 0`. -/
theorem orderedDeriv_eq_zero_of_locally_const {f : F → F}
    (hloc : ∀ t : F, t ≠ 0 → ∀ᶠ x in nhds t, f x = f t) {t : F} (ht : t ≠ 0) :
    orderedDeriv f t = 0 :=
  (hasOrderedDerivAt_zero_of_locally_const hloc ht).orderedDeriv

/-- If `f` is locally constant away from `0`, then `orderedDeriv f → 0` on `nhdsWithin 0 {0}ᶜ`. -/
theorem tendsto_orderedDeriv_zero_of_locally_const {f : F → F}
    (hloc : ∀ t : F, t ≠ 0 → ∀ᶠ x in nhds t, f x = f t) :
    Filter.Tendsto (orderedDeriv f) (nhdsWithin (0 : F) {0}ᶜ) (nhds 0) := by
  refine (tendsto_const_nhds :
    Filter.Tendsto (fun _ : F ↦ (0 : F)) (nhdsWithin (0 : F) {0}ᶜ) (nhds 0)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (orderedDeriv_eq_zero_of_locally_const hloc ht).symm

/-- If `f 0 = 0` and `m * |t| ≤ |f t|` for all `t ≠ 0` with `0 < m`, then `f` cannot have
derivative `0` at `0`. -/
theorem not_hasOrderedDerivAt_zero_of_mul_abs_le {f : F → F} {m : F}
    (hm : 0 < m) (hf0 : f 0 = 0) (hlb : ∀ t : F, t ≠ 0 → m * |t| ≤ |f t|) :
    ¬HasOrderedDerivAt f 0 0 := fun hd ↦ by
  obtain ⟨δ, hδ, hδx⟩ := hasOrderedDerivAt_iff_eps_delta.mp hd (m / 2) (half_pos hm)
  let t : F := δ / 2
  have ht_pos : 0 < t := half_pos hδ
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have habs_t : |t - 0| = t := by rw [sub_zero, abs_of_pos ht_pos]
  have hlt : |(f t - f 0) / (t - 0) - 0| < m / 2 :=
    hδx t (habs_t.symm ▸ ht_pos) (habs_t.symm ▸ half_lt_self hδ)
  rw [hf0, sub_zero, sub_zero, sub_zero, abs_div] at hlt
  have hge : m ≤ |f t| / |t| := (le_div_iff₀ (abs_pos.mpr ht_ne)).mpr (hlb t ht_ne)
  exact (hge.trans_lt hlt).not_gt (half_lt_self hm)

/-- If `f 0 = 0`, `m * |t| ≤ |f t|` for all `t ≠ 0` (`0 < m`), and `f` is differentiable at `0`,
then `orderedDeriv f 0 ≠ 0`. -/
theorem orderedDeriv_zero_ne_zero_of_mul_abs_le {f : F → F} {m : F}
    (hm : 0 < m) (hf0 : f 0 = 0) (hlb : ∀ t : F, t ≠ 0 → m * |t| ≤ |f t|)
    (hd : OrderedDifferentiableAt f 0) : orderedDeriv f 0 ≠ 0 := fun h0 ↦
  not_hasOrderedDerivAt_zero_of_mul_abs_le hm hf0 hlb
    (hasOrderedDerivAt_iff_orderedDeriv.mpr ⟨hd, h0⟩)

/-- Any function `f : F → F` with `f 0 = 0` that is locally constant on `F \ {0}` and satisfies
`m * |t| ≤ |f t| ≤ M * |t|` (`0 < m`) refutes `LimitOfDerivativesProperty F`. -/
theorem not_limitOfDerivativesProperty_of_locally_const_pinch {f : F → F} {m M : F}
    (hm : 0 < m) (hf0 : f 0 = 0) (hloc : ∀ t : F, t ≠ 0 → ∀ᶠ x in nhds t, f x = f t)
    (hlb : ∀ t : F, t ≠ 0 → m * |t| ≤ |f t|) (hub : ∀ t : F, t ≠ 0 → |f t| ≤ M * |t|) :
    ¬LimitOfDerivativesProperty F := fun hLD ↦ by
  rw [limitOfDerivativesProperty_def] at hLD
  have hd0 : HasOrderedDerivAt f 0 0 := hasOrderedDerivAt_iff_orderedDeriv.mpr
    (hLD f 0 0 (continuousAt_zero_of_abs_le_mul_abs hf0 hub)
      (eventually_orderedDifferentiableAt_of_locally_const hloc)
      (tendsto_orderedDeriv_zero_of_locally_const hloc))
  exact not_hasOrderedDerivAt_zero_of_mul_abs_le hm hf0 hlb hd0

/-- If `f 0 = 0` and `|f t| ≤ M * |t|` for all `t ≠ 0`, then `t ↦ f t ^ 2` has derivative `0`
at `0`. -/
theorem hasOrderedDerivAt_sq_zero_at_zero_of_abs_le_mul_abs {f : F → F} {M : F}
    (hf0 : f 0 = 0) (hub : ∀ t : F, t ≠ 0 → |f t| ≤ M * |t|) :
    HasOrderedDerivAt (fun t ↦ f t ^ 2) 0 0 := by
  rw [hasOrderedDerivAt_iff]
  refine tendsto_nhdsWithin_neq_zero_of_abs_le_mul_abs_sub (C := M ^ 2) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hdiv : |f x| ^ 2 / |x| ≤ M ^ 2 * |x| := (div_le_iff₀ (abs_pos.mpr hx)).mpr <|
    (pow_le_pow_left₀ (abs_nonneg (f x)) (hub x hx) 2).trans_eq (by ring)
  simpa only [hf0, zero_pow two_ne_zero, sub_zero, abs_div, abs_pow] using hdiv

/-- If `f 0 = 0`, `f` is locally constant away from `0`, and `|f t| ≤ M * |t|` for `t ≠ 0`, then
`t ↦ f t ^ 2` has derivative `0` at every point of `F`. -/
theorem hasOrderedDerivAt_sq_zero_of_locally_const_pinch {f : F → F} {M : F}
    (hf0 : f 0 = 0) (hloc : ∀ t : F, t ≠ 0 → ∀ᶠ x in nhds t, f x = f t)
    (hub : ∀ t : F, t ≠ 0 → |f t| ≤ M * |t|) (x : F) :
    HasOrderedDerivAt (fun t ↦ f t ^ 2) 0 x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact hasOrderedDerivAt_sq_zero_at_zero_of_abs_le_mul_abs hf0 hub
  · exact hasOrderedDerivAt_of_eventually_const ((hloc x hx).mono fun _ hy ↦ congrArg (· ^ 2) hy)

/-- Under the hypotheses of `hasOrderedDerivAt_sq_zero_of_locally_const_pinch`, `t ↦ f t ^ 2` is
`n` times differentiable at every point of `F` for all `n : ℕ`. -/
theorem orderedDifferentiableAtN_sq_of_locally_const_pinch {f : F → F} {M : F}
    (hf0 : f 0 = 0) (hloc : ∀ t : F, t ≠ 0 → ∀ᶠ x in nhds t, f x = f t)
    (hub : ∀ t : F, t ≠ 0 → |f t| ≤ M * |t|) (n : ℕ) (a : F) :
    OrderedDifferentiableAtN n (fun t ↦ f t ^ 2) a :=
  orderedDifferentiableAtN_of_forall_hasOrderedDerivAt_zero
    (hasOrderedDerivAt_sq_zero_of_locally_const_pinch hf0 hloc hub) n a

/-- Under the hypotheses of `hasOrderedDerivAt_sq_zero_of_locally_const_pinch`, all iterated
derivatives of `t ↦ f t ^ 2` at `0` vanish. -/
theorem iteratedOrderedDeriv_sq_zero_of_locally_const_pinch {f : F → F} {M : F}
    (hf0 : f 0 = 0) (hloc : ∀ t : F, t ≠ 0 → ∀ᶠ x in nhds t, f x = f t)
    (hub : ∀ t : F, t ≠ 0 → |f t| ≤ M * |t|) (k : ℕ) :
    iteratedOrderedDeriv k (fun t ↦ f t ^ 2) 0 = 0 := by
  cases k with
  | zero => simp [hf0]
  | succ m =>
    exact iteratedOrderedDeriv_eq_zero_of_forall_hasOrderedDerivAt_zero
      (hasOrderedDerivAt_sq_zero_of_locally_const_pinch hf0 hloc hub) (Nat.succ_pos m) 0

/-- Any function `f : F → F` with `f 0 = 0` that is locally constant on `F \ {0}` and satisfies
`m * |t| ≤ |f t| ≤ M * |t|` (`0 < m`) refutes `TaylorPeanoProperty F` via `h(t) = f(t)^2` at
order `n = 2`. -/
theorem not_taylorPeanoProperty_of_locally_const_pinch {f : F → F} {m M : F}
    (hm : 0 < m) (hf0 : f 0 = 0) (hloc : ∀ t : F, t ≠ 0 → ∀ᶠ x in nhds t, f x = f t)
    (hlb : ∀ t : F, t ≠ 0 → m * |t| ≤ |f t|) (hub : ∀ t : F, t ≠ 0 → |f t| ≤ M * |t|) :
    ¬TaylorPeanoProperty F := fun hTP ↦ by
  rw [taylorPeanoProperty_def] at hTP
  let h : F → F := fun t ↦ f t ^ 2
  have htend := hTP 2 (by decide) h 0
    (orderedDifferentiableAtN_sq_of_locally_const_pinch hf0 hloc hub 2 0)
  have hsum : ∀ x : F, ∑ k ∈ Finset.range (2 + 1),
      (iteratedOrderedDeriv k h 0 / (k.factorial : F)) * (x - 0) ^ k = 0 := fun x ↦
    Finset.sum_eq_zero fun k _ ↦ by
      rw [iteratedOrderedDeriv_sq_zero_of_locally_const_pinch hf0 hloc hub k, zero_div, zero_mul]
  have hlt := htend.eventually (gt_mem_nhds (pow_pos hm 2))
  have hge : ∀ᶠ x in nhdsWithin (0 : F) {0}ᶜ, m ^ 2 ≤ (1 / (x - 0) ^ 2) *
      (h x - ∑ k ∈ Finset.range (2 + 1),
        (iteratedOrderedDeriv k h 0 / (k.factorial : F)) * (x - 0) ^ k) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [hsum x, sub_zero, sub_zero]
    have hdiv_ge : m ≤ |f x| / |x| := (le_div_iff₀ (abs_pos.mpr hx)).mpr (hlb x hx)
    refine (pow_le_pow_left₀ hm.le hdiv_ge 2).trans_eq ?_
    dsimp only [h]; rw [div_pow, sq_abs, sq_abs, one_div_mul_eq_div]
  let _ := nhdsWithin_compl_singleton_neBot (0 : F)
  obtain ⟨_, hx_lt, hx_ge⟩ := (hlt.and hge).exists
  exact hx_lt.not_ge hx_ge

end PinchMechanism

/-! ### 2. Incomplete Archimedean ordered fields -/

section OrderRingHomLemmas

variable {F K : Type*} [Field F] [LinearOrder F] [Field K] [LinearOrder K]

/-- Every order-ring homomorphism between ordered fields is strictly monotone. -/
theorem strictMono_orderRingHom (ψ : F →+*o K) : StrictMono ψ :=
  ψ.monotone'.strictMono_of_injective ψ.toRingHom.injective

/-- An order-ring homomorphism between ordered fields reflects and preserves `≤`. -/
theorem orderRingHom_le_iff (ψ : F →+*o K) {x y : F} : ψ x ≤ ψ y ↔ x ≤ y :=
  (strictMono_orderRingHom ψ).le_iff_le

/-- An order-ring homomorphism between ordered fields reflects and preserves `<`. -/
theorem orderRingHom_lt_iff (ψ : F →+*o K) {x y : F} : ψ x < ψ y ↔ x < y :=
  (strictMono_orderRingHom ψ).lt_iff_lt

variable [IsStrictOrderedRing F] [IsStrictOrderedRing K]

/-- An order-ring homomorphism between ordered fields commutes with `|·|`. -/
theorem map_abs_orderRingHom (ψ : F →+*o K) (x : F) : ψ |x| = |ψ x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (by simpa using (orderRingHom_le_iff ψ).mpr hx)]
  · rw [abs_of_nonpos hx, abs_of_nonpos (by simpa using (orderRingHom_le_iff ψ).mpr hx), map_neg]

end OrderRingHomLemmas

section ArchimedeanCutSeq

/-- The dyadic cut sequence `c_n = 2^{-n} c₀` in `ℝ` parameterized by `c₀ : ℝ` and `n : ℤ`. -/
noncomputable def archCutSeq (c₀ : ℝ) (n : ℤ) : ℝ :=
  (2 : ℝ) ^ (-n) * c₀

theorem archCutSeq_def (c₀ : ℝ) (n : ℤ) : archCutSeq c₀ n = (2 : ℝ) ^ (-n) * c₀ := by rfl

/-- If `0 < c₀`, every term `archCutSeq c₀ n` is positive. -/
theorem archCutSeq_pos {c₀ : ℝ} (hc₀ : 0 < c₀) (n : ℤ) : 0 < archCutSeq c₀ n :=
  mul_pos (zpow_pos two_pos (-n)) hc₀

/-- Dyadic doubling relation `c_{n-1} = 2 c_n`. -/
theorem archCutSeq_sub_one (c₀ : ℝ) (n : ℤ) :
    archCutSeq c₀ (n - 1) = 2 * archCutSeq c₀ n := by
  rw [archCutSeq_def, archCutSeq_def, show -(n - 1) = -n + 1 by ring,
    zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
  ring

/-- Dyadic halving relation `c_n = (1 / 2) c_{n-1}`. -/
theorem archCutSeq_eq_half_mul_sub_one (c₀ : ℝ) (n : ℤ) :
    archCutSeq c₀ n = (1 / 2 : ℝ) * archCutSeq c₀ (n - 1) := by
  rw [archCutSeq_sub_one]; ring

/-- Lower dyadic bound `2^{-(n+1)} < c_n` when `1 / 2 < c₀`. -/
theorem two_zpow_neg_add_one_lt_archCutSeq {c₀ : ℝ} (hc₀ : 1 / 2 < c₀) (n : ℤ) :
    (2 : ℝ) ^ (-(n + 1)) < archCutSeq c₀ n := by
  rw [archCutSeq_def, show -(n + 1) = -n - 1 by ring,
    zpow_sub_one₀ (two_ne_zero : (2 : ℝ) ≠ 0), ← one_div]
  exact mul_lt_mul_of_pos_left hc₀ (zpow_pos two_pos (-n))

/-- Upper dyadic bound `c_n < 2^{-n}` when `c₀ < 1`. -/
theorem archCutSeq_lt_two_zpow_neg {c₀ : ℝ} (hc₀ : c₀ < 1) (n : ℤ) :
    archCutSeq c₀ n < (2 : ℝ) ^ (-n) := by
  rw [archCutSeq_def]
  simpa using mul_lt_mul_of_pos_left hc₀ (zpow_pos two_pos (-n))

/-- Monotonicity across distinct indices: if `m < n` and `0 ≤ c₀`, then `c_{n-1} ≤ c_m`. -/
theorem archCutSeq_sub_one_le_of_lt {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {m n : ℤ} (hmn : m < n) :
    archCutSeq c₀ (n - 1) ≤ archCutSeq c₀ m := by
  rw [archCutSeq_def, archCutSeq_def]
  have hexp : -(n - 1) ≤ -m := by omega
  exact mul_le_mul_of_nonneg_right
    (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp) hc₀

end ArchimedeanCutSeq

section ArchimedeanPartitionBasic

variable {F : Type*} [Field F] [LinearOrder F]

/-- If `c₀ ∉ Set.range φ` for `φ : F →+*o ℝ`, then `archCutSeq c₀ n ∉ Set.range φ` for every
`n : ℤ`. -/
theorem archCutSeq_not_mem_range (φ : F →+*o ℝ) {c₀ : ℝ}
    (hc₀ : c₀ ∉ Set.range φ) (n : ℤ) :
    archCutSeq c₀ n ∉ Set.range φ := by
  rintro ⟨x, hx⟩
  apply hc₀
  refine ⟨(2 : F) ^ n * x, ?_⟩
  have hmap : φ ((2 : F) ^ n * x) = (2 : ℝ) ^ n * φ x := by
    rw [map_mul, map_zpow₀, map_ofNat]
  rw [hmap, hx, archCutSeq_def, ← mul_assoc, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0),
    add_neg_cancel, zpow_zero, one_mul]

/-- The `n`-th dyadic shell `I_n = {x ∈ F : c_n < |φ x| < c_{n-1}}` associated to an order-ring
embedding `φ : F →+*o ℝ` and base point `c₀ : ℝ`. -/
def archPartitionSet (φ : F →+*o ℝ) (c₀ : ℝ) (n : ℤ) : Set F :=
  {x : F | archCutSeq c₀ n < |φ x| ∧ |φ x| < archCutSeq c₀ (n - 1)}

theorem archPartitionSet_def (φ : F →+*o ℝ) (c₀ : ℝ) (n : ℤ) :
    archPartitionSet φ c₀ n =
      {x : F | archCutSeq c₀ n < |φ x| ∧ |φ x| < archCutSeq c₀ (n - 1)} := by rfl

@[simp, grind =]
theorem mem_archPartitionSet_iff {φ : F →+*o ℝ} {c₀ : ℝ} {n : ℤ} {x : F} :
    x ∈ archPartitionSet φ c₀ n ↔
      archCutSeq c₀ n < |φ x| ∧ |φ x| < archCutSeq c₀ (n - 1) := Iff.rfl

/-- Characterization of `archPartitionSet φ c₀ n` as the union of two symmetric open intervals
`(-c_{n-1}, -c_n) ∪ (c_n, c_{n-1})` in `ℝ` pulled back along `φ`. -/
theorem mem_archPartitionSet_iff_mem_union_Ioo (φ : F →+*o ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (n : ℤ) (x : F) :
    x ∈ archPartitionSet φ c₀ n ↔
      φ x ∈ Set.Ioo (-archCutSeq c₀ (n - 1)) (-archCutSeq c₀ n) ∪
        Set.Ioo (archCutSeq c₀ n) (archCutSeq c₀ (n - 1)) := by
  have hcn : 0 < archCutSeq c₀ n := archCutSeq_pos hc₀ n
  rw [mem_archPartitionSet_iff, Set.mem_union, Set.mem_Ioo, Set.mem_Ioo]
  rcases le_or_gt 0 (φ x) with hx | hx
  · rw [abs_of_nonneg hx]
    exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun h' ↦ absurd (h'.2.trans (by linarith))
      (not_lt.mpr hx)) id⟩
  · rw [abs_of_neg hx]
    refine ⟨fun ⟨h1, h2⟩ ↦ Or.inl ⟨by linarith, by linarith⟩, fun h ↦ ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact ⟨by linarith, by linarith⟩
    · exact absurd (hcn.trans h1) (not_lt.mpr hx.le)

/-- `0` does not belong to `archPartitionSet φ c₀ n` when `0 < c₀`. -/
theorem zero_not_mem_archPartitionSet (φ : F →+*o ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) (n : ℤ) :
    (0 : F) ∉ archPartitionSet φ c₀ n := by
  rw [mem_archPartitionSet_iff, map_zero, abs_zero]
  exact fun ⟨h, _⟩ ↦ (archCutSeq_pos hc₀ n).not_gt h

/-- Every element of `archPartitionSet φ c₀ n` (`0 < c₀`) is nonzero. -/
theorem ne_zero_of_mem_archPartitionSet {φ : F →+*o ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀) {n : ℤ} {x : F}
    (hx : x ∈ archPartitionSet φ c₀ n) : x ≠ 0 :=
  fun h0 ↦ zero_not_mem_archPartitionSet φ hc₀ n (h0 ▸ hx)

/-- Distinct dyadic shells `archPartitionSet φ c₀ m` and `archPartitionSet φ c₀ n` are disjoint. -/
theorem disjoint_archPartitionSet (φ : F →+*o ℝ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {m n : ℤ}
    (hmn : m ≠ n) :
    Disjoint (archPartitionSet φ c₀ m) (archPartitionSet φ c₀ n) := by
  rw [Set.disjoint_left]
  intro x hxm hxn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact (hxn.2.trans_le (archCutSeq_sub_one_le_of_lt hc₀ hlt)).not_gt hxm.1
  · exact (hxm.2.trans_le (archCutSeq_sub_one_le_of_lt hc₀ hgt)).not_gt hxn.1

/-- Each dyadic shell `archPartitionSet φ c₀ n` (`0 < c₀`) is nonempty, witnessed by a positive
rational cast. -/
theorem archPartitionSet_nonempty (φ : F →+*o ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) (n : ℤ) :
    (archPartitionSet φ c₀ n).Nonempty := by
  have hcn : 0 < archCutSeq c₀ n := archCutSeq_pos hc₀ n
  have hlt : archCutSeq c₀ n < archCutSeq c₀ (n - 1) := by
    rw [archCutSeq_sub_one]; linarith
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  have hq_pos : (0 : ℝ) < (q : ℝ) := hcn.trans hq1
  refine ⟨(q : F), ?_⟩
  rw [mem_archPartitionSet_iff, map_ratCast, abs_of_pos hq_pos]
  exact ⟨hq1, hq2⟩

end ArchimedeanPartitionBasic

section ArchimedeanIncompleteness

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- In an Archimedean ordered field `F`, the canonical order-ring embedding `F →+*o ℝ` is strictly
monotone. -/
theorem strictMono_inducedOrderRingHom_real [Archimedean F] :
    StrictMono (ConditionallyCompleteLinearOrderedField.inducedOrderRingHom F ℝ) :=
  strictMono_orderRingHom _

/-- If an Archimedean ordered field `F` fails `LeastUpperBoundProperty`, then its canonical
order-ring embedding into `ℝ` is not surjective. -/
theorem not_surjective_inducedOrderRingHom_real_of_not_lub [Archimedean F]
    (hNotLub : ¬LeastUpperBoundProperty F) :
    ¬Function.Surjective (ConditionallyCompleteLinearOrderedField.inducedOrderRingHom F ℝ) := by
  let φ : F →+*o ℝ := ConditionallyCompleteLinearOrderedField.inducedOrderRingHom F ℝ
  intro hsurj
  have hbij : Function.Bijective φ := ⟨(strictMono_orderRingHom φ).injective, hsurj⟩
  let iso : F ≃+*o ℝ :=
    { RingEquiv.ofBijective φ.toRingHom hbij with
      map_le_map_iff' := orderRingHom_le_iff φ }
  exact hNotLub (LeastUpperBoundProperty.of_orderRingIso iso leastUpperBoundProperty_real)

/-- Every incomplete Archimedean ordered field `F` misses at least one real number under its
canonical embedding into `ℝ`. -/
theorem exists_not_mem_range_inducedOrderRingHom_real [Archimedean F]
    (hNotLub : ¬LeastUpperBoundProperty F) :
    ∃ c : ℝ, c ∉ Set.range (ConditionallyCompleteLinearOrderedField.inducedOrderRingHom F ℝ) := by
  by_contra! hall
  exact not_surjective_inducedOrderRingHom_real_of_not_lub hNotLub fun y ↦ hall y

/-- In an incomplete Archimedean ordered field `F`, there exists `c₀ ∈ ℝ \ Set.range φ` with
`1 / 2 < c₀ < 1`, constructed via `c₀ = (c - ⌊c⌋) * (1 - 1 / 2) + 1 / 2`. -/
theorem exists_archCutBase_of_not_lub [Archimedean F] (hNotLub : ¬LeastUpperBoundProperty F) :
    ∃ c₀ : ℝ, 1 / 2 < c₀ ∧ c₀ < 1 ∧
      c₀ ∉ Set.range (ConditionallyCompleteLinearOrderedField.inducedOrderRingHom F ℝ) := by
  let φ : F →+*o ℝ := ConditionallyCompleteLinearOrderedField.inducedOrderRingHom F ℝ
  obtain ⟨c, hc⟩ := exists_not_mem_range_inducedOrderRingHom_real hNotLub
  let k : ℤ := ⌊c⌋
  have hk_le : (k : ℝ) ≤ c := Int.floor_le c
  have hc_lt : c < (k : ℝ) + 1 := Int.lt_floor_add_one c
  have hk_mem : (k : ℝ) ∈ Set.range φ := ⟨(k : F), map_intCast φ k⟩
  have hk_ne : (k : ℝ) ≠ c := fun heq ↦ hc (heq ▸ hk_mem)
  have hk_lt : (k : ℝ) < c := hk_le.lt_of_ne hk_ne
  let c₀ : ℝ := (c - (k : ℝ)) * (1 - 1 / 2) + 1 / 2
  refine ⟨c₀, by dsimp [c₀]; linarith, by dsimp [c₀]; linarith, ?_⟩
  rintro ⟨x, hx⟩
  apply hc
  refine ⟨2 * x - 1 + (k : F), ?_⟩
  have hmap : φ (2 * x - 1 + (k : F)) = 2 * φ x - 1 + (k : ℝ) := by
    simp [map_add, map_sub, map_mul, map_intCast, map_ofNat]
  rw [hmap, hx]
  dsimp [c₀]
  linarith

/-- Every nonzero element `x : F` belongs to a unique dyadic shell `archPartitionSet φ c₀ n` when
`0 < c₀` and `c₀ ∉ Set.range φ`. -/
theorem existsUnique_mem_archPartitionSet (φ : F →+*o ℝ) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hc₀_not_mem : c₀ ∉ Set.range φ) {x : F} (hx : x ≠ 0) :
    ∃! n : ℤ, x ∈ archPartitionSet φ c₀ n := by
  have hx_abs : 0 < |x| := abs_pos.mpr hx
  have hφ_abs : 0 < |φ x| := by
    rw [← map_abs_orderRingHom]
    simpa using (orderRingHom_lt_iff φ).mpr hx_abs
  obtain ⟨m, hm_le, hm_lt⟩ := exists_mem_Ico_zpow (div_pos hφ_abs hc₀) one_lt_two
  let n : ℤ := -m
  have hle_cn : archCutSeq c₀ n ≤ |φ x| := by
    rw [archCutSeq_def, neg_neg]
    exact (le_div_iff₀ hc₀).mp hm_le
  have hlt_cn1 : |φ x| < archCutSeq c₀ (n - 1) := by
    rw [archCutSeq_def, show -(n - 1) = m + 1 by dsimp [n]; ring]
    exact (div_lt_iff₀ hc₀).mp hm_lt
  have hne_cn : archCutSeq c₀ n ≠ |φ x| := by
    intro heq
    apply archCutSeq_not_mem_range φ hc₀_not_mem n
    exact ⟨|x|, by rw [map_abs_orderRingHom, heq]⟩
  refine ⟨n, ⟨hle_cn.lt_of_ne hne_cn, hlt_cn1⟩, fun k hk ↦ ?_⟩
  by_contra hkn
  exact Set.disjoint_left.mp (disjoint_archPartitionSet φ hc₀.le hkn) hk
    ⟨hle_cn.lt_of_ne hne_cn, hlt_cn1⟩

end ArchimedeanIncompleteness

section ArchimedeanTopology

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [TopologicalSpace F] [OrderTopology F]

/-- Each dyadic shell `archPartitionSet φ c₀ n` (`0 < c₀`) is open in the order topology of `F`. -/
theorem isOpen_archPartitionSet (φ : F →+*o ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) (n : ℤ) :
    IsOpen (archPartitionSet φ c₀ n) := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  obtain ⟨q₁, hcn_q₁, hq₁_t⟩ := exists_rat_btwn ht.1
  obtain ⟨q₂, ht_q₂, hq₂_cn1⟩ := exists_rat_btwn ht.2
  have hq₁_pos_real : (0 : ℝ) < (q₁ : ℝ) := (archCutSeq_pos hc₀ n).trans hcn_q₁
  have hq₁_pos : (0 : F) < (q₁ : F) := by
    rwa [← orderRingHom_lt_iff φ, map_zero, map_ratCast]
  have ht_abs_gt : (q₁ : F) < |t| := by
    rwa [← orderRingHom_lt_iff φ, map_ratCast, map_abs_orderRingHom]
  have ht_abs_lt : |t| < (q₂ : F) := by
    rwa [← orderRingHom_lt_iff φ, map_abs_orderRingHom, map_ratCast]
  have ht_ne : t ≠ 0 := ne_zero_of_mem_archPartitionSet hc₀ ht
  rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
  · rw [abs_of_neg ht_neg] at ht_abs_gt ht_abs_lt
    have ht_mem : t ∈ Set.Ioo (-(q₂ : F)) (-(q₁ : F)) := ⟨by linarith, by linarith⟩
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht_mem) fun x ⟨hx1, hx2⟩ ↦ ?_
    have hx_neg : x < 0 := hx2.trans (by linarith)
    have hx_abs_gt : (q₁ : ℝ) < |φ x| := by
      rw [← map_abs_orderRingHom, abs_of_neg hx_neg, ← map_ratCast φ, orderRingHom_lt_iff]
      linarith
    have hx_abs_lt : |φ x| < (q₂ : ℝ) := by
      rw [← map_abs_orderRingHom, abs_of_neg hx_neg, ← map_ratCast φ, orderRingHom_lt_iff]
      linarith
    exact ⟨hcn_q₁.trans hx_abs_gt, hx_abs_lt.trans hq₂_cn1⟩
  · rw [abs_of_pos ht_pos] at ht_abs_gt ht_abs_lt
    have ht_mem : t ∈ Set.Ioo (q₁ : F) (q₂ : F) := ⟨ht_abs_gt, ht_abs_lt⟩
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht_mem) fun x ⟨hx1, hx2⟩ ↦ ?_
    have hx_pos : 0 < x := hq₁_pos.trans hx1
    have hx_abs_gt : (q₁ : ℝ) < |φ x| := by
      rw [← map_abs_orderRingHom, abs_of_pos hx_pos, ← map_ratCast φ, orderRingHom_lt_iff]
      exact hx1
    have hx_abs_lt : |φ x| < (q₂ : ℝ) := by
      rw [← map_abs_orderRingHom, abs_of_pos hx_pos, ← map_ratCast φ, orderRingHom_lt_iff]
      exact hx2
    exact ⟨hcn_q₁.trans hx_abs_gt, hx_abs_lt.trans hq₂_cn1⟩

/-- In any incomplete Archimedean ordered field `F`, there exists `f : F → F` with `f 0 = 0` that
is locally constant away from `0` and satisfies `(1 / 2) * |t| < |f t| < 2 * |t|` for all
`t ≠ 0`. -/
theorem exists_archimedean_pinch_counterexample
    (hArch : ArchimedeanProperty F) (hNotLub : ¬LeastUpperBoundProperty F) :
    ∃ f : F → F, f 0 = 0 ∧
      (∀ t : F, t ≠ 0 → ∀ᶠ x in nhds t, f x = f t) ∧
      ∀ t : F, t ≠ 0 → (1 / 2 : F) * |t| < |f t| ∧ |f t| < 2 * |t| := by
  classical
  have _ : Archimedean F := archimedeanProperty_iff_archimedean.mp hArch
  let φ : F →+*o ℝ := ConditionallyCompleteLinearOrderedField.inducedOrderRingHom F ℝ
  obtain ⟨c₀, hc₀_half, _, hc₀_not_mem⟩ := exists_archCutBase_of_not_lub hNotLub
  have hc₀_pos : 0 < c₀ := by linarith
  let a : ℤ → F := fun n ↦ (archPartitionSet_nonempty φ hc₀_pos n).some
  have ha_mem : ∀ n : ℤ, a n ∈ archPartitionSet φ c₀ n :=
    fun n ↦ (archPartitionSet_nonempty φ hc₀_pos n).some_mem
  let f : F → F := fun t ↦
    if ht : t = 0 then 0
    else a (Classical.choose (existsUnique_mem_archPartitionSet φ hc₀_pos hc₀_not_mem ht))
  have hf0 : f 0 = 0 := by dsimp [f]; rw [dite_eq_left rfl]
  have hf_on : ∀ (n : ℤ) {x : F}, x ∈ archPartitionSet φ c₀ n → f x = a n := by
    intro n x hx
    have hx_ne : x ≠ 0 := ne_zero_of_mem_archPartitionSet hc₀_pos hx
    dsimp [f]
    rw [dite_eq_right hx_ne]
    have huniq := existsUnique_mem_archPartitionSet φ hc₀_pos hc₀_not_mem hx_ne
    have hchoose : Classical.choose huniq = n :=
      (Classical.choose_spec huniq).2 n hx |>.symm
    rw [hchoose]
  refine ⟨f, hf0, ?_, ?_⟩
  · intro t ht
    obtain ⟨n, htn, _⟩ := existsUnique_mem_archPartitionSet φ hc₀_pos hc₀_not_mem ht
    have hft : f t = a n := hf_on n htn
    exact Filter.eventually_of_mem ((isOpen_archPartitionSet φ hc₀_pos n).mem_nhds htn)
      fun x hx ↦ (hf_on n hx).trans hft.symm
  · intro t ht
    obtain ⟨n, htn, _⟩ := existsUnique_mem_archPartitionSet φ hc₀_pos hc₀_not_mem ht
    have hft : f t = a n := hf_on n htn
    have han : a n ∈ archPartitionSet φ c₀ n := ha_mem n
    rw [hft]
    have hlow_real : φ ((1 / 2 : F) * |t|) < φ |a n| := by
      rw [map_mul, map_div₀, map_one, map_ofNat, map_abs_orderRingHom, map_abs_orderRingHom]
      calc (1 / 2 : ℝ) * |φ t| < (1 / 2 : ℝ) * archCutSeq c₀ (n - 1) :=
            mul_lt_mul_of_pos_left htn.2 (by norm_num)
        _ = archCutSeq c₀ n := (archCutSeq_eq_half_mul_sub_one c₀ n).symm
        _ < |φ (a n)| := han.1
    have hhigh_real : φ |a n| < φ (2 * |t|) := by
      rw [map_mul, map_ofNat, map_abs_orderRingHom, map_abs_orderRingHom]
      calc |φ (a n)| < archCutSeq c₀ (n - 1) := han.2
        _ = 2 * archCutSeq c₀ n := archCutSeq_sub_one c₀ n
        _ < 2 * |φ t| := mul_lt_mul_of_pos_left htn.1 two_pos
    exact ⟨(orderRingHom_lt_iff φ).mp hlow_real, (orderRingHom_lt_iff φ).mp hhigh_real⟩

/-- Every incomplete Archimedean ordered field fails `LimitOfDerivativesProperty`. -/
theorem not_limitOfDerivativesProperty_of_archimedean_not_lub
    (hArch : ArchimedeanProperty F) (hNotLub : ¬LeastUpperBoundProperty F) :
    ¬LimitOfDerivativesProperty F := by
  obtain ⟨f, hf0, hloc, hbounds⟩ := exists_archimedean_pinch_counterexample hArch hNotLub
  exact not_limitOfDerivativesProperty_of_locally_const_pinch
    (m := (1 / 2 : F)) (M := (2 : F)) one_half_pos hf0 hloc
    (fun t ht ↦ (hbounds t ht).1.le) (fun t ht ↦ (hbounds t ht).2.le)

/-- Every incomplete Archimedean ordered field fails `TaylorPeanoProperty`. -/
theorem not_taylorPeanoProperty_of_archimedean_not_lub
    (hArch : ArchimedeanProperty F) (hNotLub : ¬LeastUpperBoundProperty F) :
    ¬TaylorPeanoProperty F := by
  obtain ⟨f, hf0, hloc, hbounds⟩ := exists_archimedean_pinch_counterexample hArch hNotLub
  exact not_taylorPeanoProperty_of_locally_const_pinch
    (m := (1 / 2 : F)) (M := (2 : F)) one_half_pos hf0 hloc
    (fun t ht ↦ (hbounds t ht).1.le) (fun t ht ↦ (hbounds t ht).2.le)

end ArchimedeanTopology

/-! ### 3. Non-Archimedean ordered fields and Archimedean classes -/

section ArchimedeanRelationsDefs

variable {F : Type*} [Field F] [LinearOrder F]

/-- The infinitesimal relation `p ≪ q` on an ordered field `F`, meaning `(n : F) * |p| < |q|` for
every positive integer `n ≥ 1`. -/
def IsInfinitesimalRel (p q : F) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n : F) * |p| < |q|

theorem isInfinitesimalRel_def (p q : F) :
    IsInfinitesimalRel p q = (∀ n : ℕ, 1 ≤ n → (n : F) * |p| < |q|) := by rfl

theorem isInfinitesimalRel_iff {p q : F} :
    IsInfinitesimalRel p q ↔ ∀ n : ℕ, 1 ≤ n → (n : F) * |p| < |q| := Iff.rfl

/-- Specializing `IsInfinitesimalRel p q` at `n = 1` gives `|p| < |q|`. -/
theorem IsInfinitesimalRel.lt_abs {p q : F} (h : IsInfinitesimalRel p q) : |p| < |q| := by
  simpa using h 1 le_rfl

/-- Archimedean equivalence `p ~ q` on an ordered field `F`: either `p = q = 0`, or there exist
positive integers `m, n ≥ 1` such that `|q| < (n : F) * |p|` and `|p| < (m : F) * |q|`. -/
def IsArchimedeanEquiv (p q : F) : Prop :=
  (p = 0 ∧ q = 0) ∨
    ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ |q| < (n : F) * |p| ∧ |p| < (m : F) * |q|

theorem isArchimedeanEquiv_def (p q : F) :
    IsArchimedeanEquiv p q =
      ((p = 0 ∧ q = 0) ∨
        ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ |q| < (n : F) * |p| ∧ |p| < (m : F) * |q|) := by rfl

theorem isArchimedeanEquiv_iff {p q : F} :
    IsArchimedeanEquiv p q ↔
      (p = 0 ∧ q = 0) ∨
        ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ |q| < (n : F) * |p| ∧ |p| < (m : F) * |q| := Iff.rfl

/-- Whenever `p ≠ 0` or `q ≠ 0`, `IsArchimedeanEquiv p q` reduces to the existence of positive
integers `m, n ≥ 1` with `|q| < (n : F) * |p|` and `|p| < (m : F) * |q|`. -/
theorem isArchimedeanEquiv_iff_exists_pos_nat {p q : F} (h : p ≠ 0 ∨ q ≠ 0) :
    IsArchimedeanEquiv p q ↔
      ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ |q| < (n : F) * |p| ∧ |p| < (m : F) * |q| := by
  rw [isArchimedeanEquiv_iff]
  refine ⟨fun hpq ↦ hpq.elim (fun ⟨hp0, hq0⟩ ↦ ?_) id, Or.inr⟩
  rcases h with hp | hq
  · exact absurd hp0 hp
  · exact absurd hq0 hq

/-- Characterization of `IsArchimedeanEquiv p q` when `p ≠ 0`. -/
theorem isArchimedeanEquiv_of_ne_zero_left {p q : F} (hp : p ≠ 0) :
    IsArchimedeanEquiv p q ↔
      ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ |q| < (n : F) * |p| ∧ |p| < (m : F) * |q| :=
  isArchimedeanEquiv_iff_exists_pos_nat (Or.inl hp)

/-- Characterization of `IsArchimedeanEquiv p q` when `q ≠ 0`. -/
theorem isArchimedeanEquiv_of_ne_zero_right {p q : F} (hq : q ≠ 0) :
    IsArchimedeanEquiv p q ↔
      ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ |q| < (n : F) * |p| ∧ |p| < (m : F) * |q| :=
  isArchimedeanEquiv_iff_exists_pos_nat (Or.inr hq)

end ArchimedeanRelationsDefs

section ArchimedeanRelationsAlg

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- `0` is infinitesimal relative to `q` if and only if `q ≠ 0`. -/
theorem isInfinitesimalRel_zero_left {q : F} : IsInfinitesimalRel 0 q ↔ q ≠ 0 := by
  rw [isInfinitesimalRel_iff]
  refine ⟨fun h hq0 ↦ ?_, fun hq _ _ ↦ by simpa using abs_pos.mpr hq⟩
  have h1 := h 1 le_rfl; simp [hq0] at h1

/-- No element is infinitesimal relative to `0`. -/
theorem not_isInfinitesimalRel_zero_right (p : F) : ¬IsInfinitesimalRel p 0 := fun h ↦ by
  have h1 := h.lt_abs; rw [abs_zero] at h1; exact h1.not_ge (abs_nonneg p)

/-- `IsInfinitesimalRel` is invariant under taking absolute value in the first argument. -/
theorem isInfinitesimalRel_abs_left (p q : F) :
    IsInfinitesimalRel |p| q ↔ IsInfinitesimalRel p q := by simp [isInfinitesimalRel_iff]

/-- `IsInfinitesimalRel` is invariant under taking absolute value in the second argument. -/
theorem isInfinitesimalRel_abs_right (p q : F) :
    IsInfinitesimalRel p |q| ↔ IsInfinitesimalRel p q := by simp [isInfinitesimalRel_iff]

/-- When `q ≠ 0`, `IsInfinitesimalRel p q` is equivalent to `(n : F) * |p| < |q|` for all `n : ℕ`
(including `n = 0`). -/
theorem isInfinitesimalRel_iff_forall_nat {p q : F} (hq : q ≠ 0) :
    IsInfinitesimalRel p q ↔ ∀ n : ℕ, (n : F) * |p| < |q| := by
  rw [isInfinitesimalRel_iff]
  refine ⟨fun h n ↦ ?_, fun h n _ ↦ h n⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using abs_pos.mpr hq
  · exact h n (Nat.one_le_iff_ne_zero.mpr hn)

/-- When `q ≠ 0`, `p ≪ q` holds if and only if `ArchimedeanClass.mk q < ArchimedeanClass.mk p`
(where smaller elements lie in larger `ArchimedeanClass`es). -/
theorem isInfinitesimalRel_iff_archimedeanClass_lt {p q : F} (hq : q ≠ 0) :
    IsInfinitesimalRel p q ↔ ArchimedeanClass.mk q < ArchimedeanClass.mk p := by
  rw [isInfinitesimalRel_iff_forall_nat hq, ArchimedeanClass.mk_lt_mk]; simp_rw [nsmul_eq_mul]

/-- `IsArchimedeanEquiv x 0` holds if and only if `x = 0`. -/
@[simp, grind =]
theorem isArchimedeanEquiv_zero_right {x : F} : IsArchimedeanEquiv x 0 ↔ x = 0 := by
  rw [isArchimedeanEquiv_iff]
  refine ⟨fun h ↦ ?_, fun hx ↦ Or.inl ⟨hx, rfl⟩⟩
  rcases h with ⟨hx, _⟩ | ⟨_, _, _, _, _, hlt⟩
  · exact hx
  · simp only [abs_zero, mul_zero] at hlt; exact absurd hlt (not_lt.mpr (abs_nonneg x))

/-- `IsArchimedeanEquiv 0 x` holds if and only if `x = 0`. -/
@[simp, grind =]
theorem isArchimedeanEquiv_zero_left {x : F} : IsArchimedeanEquiv 0 x ↔ x = 0 := by
  rw [isArchimedeanEquiv_iff]
  refine ⟨fun h ↦ ?_, fun hx ↦ Or.inl ⟨rfl, hx⟩⟩
  rcases h with ⟨_, hx⟩ | ⟨_, _, _, _, hlt, _⟩
  · exact hx
  · simp only [abs_zero, mul_zero] at hlt; exact absurd hlt (not_lt.mpr (abs_nonneg x))

/-- The Archimedean equivalence class of `0` is `{0}`. -/
theorem setOf_isArchimedeanEquiv_zero : {x : F | IsArchimedeanEquiv x 0} = {0} := by ext x; simp

/-- `IsArchimedeanEquiv p q` coincides with equality of Archimedean classes
`ArchimedeanClass.mk p = ArchimedeanClass.mk q`. -/
theorem isArchimedeanEquiv_iff_archimedeanClass_mk_eq {p q : F} :
    IsArchimedeanEquiv p q ↔ ArchimedeanClass.mk p = ArchimedeanClass.mk q := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [ArchimedeanClass.top_eq_mk_iff]
  · rcases eq_or_ne q 0 with rfl | hq
    · simp [hp]
    · rw [isArchimedeanEquiv_of_ne_zero_left hp, le_antisymm_iff,
        ArchimedeanClass.mk_le_mk_iff_lt hp, ArchimedeanClass.mk_le_mk_iff_lt hq]
      simp_rw [nsmul_eq_mul]
      refine ⟨fun ⟨m, n, _, _, hqn, hpm⟩ ↦ ⟨⟨n, hqn⟩, ⟨m, hpm⟩⟩, fun ⟨⟨n, hqn⟩, ⟨m, hpm⟩⟩ ↦ ?_⟩
      have hn : 1 ≤ n := by
        rcases eq_or_ne n 0 with rfl | hn0
        · simp only [Nat.cast_zero, zero_mul] at hqn; exact absurd hqn (not_lt.mpr (abs_nonneg q))
        · exact Nat.one_le_iff_ne_zero.mpr hn0
      have hm : 1 ≤ m := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp only [Nat.cast_zero, zero_mul] at hpm; exact absurd hpm (not_lt.mpr (abs_nonneg p))
        · exact Nat.one_le_iff_ne_zero.mpr hm0
      exact ⟨m, n, hm, hn, hqn, hpm⟩

/-- Reflexivity of `IsArchimedeanEquiv`. -/
@[refl]
theorem IsArchimedeanEquiv.refl (x : F) : IsArchimedeanEquiv x x :=
  isArchimedeanEquiv_iff_archimedeanClass_mk_eq.mpr rfl

/-- Symmetry of `IsArchimedeanEquiv`. -/
@[symm]
theorem IsArchimedeanEquiv.symm {p q : F} (h : IsArchimedeanEquiv p q) :
    IsArchimedeanEquiv q p :=
  isArchimedeanEquiv_iff_archimedeanClass_mk_eq.mpr
    (isArchimedeanEquiv_iff_archimedeanClass_mk_eq.mp h).symm

/-- Transitivity of `IsArchimedeanEquiv`. -/
@[trans]
theorem IsArchimedeanEquiv.trans {p q r : F}
    (hpq : IsArchimedeanEquiv p q) (hqr : IsArchimedeanEquiv q r) :
    IsArchimedeanEquiv p r :=
  isArchimedeanEquiv_iff_archimedeanClass_mk_eq.mpr
    ((isArchimedeanEquiv_iff_archimedeanClass_mk_eq.mp hpq).trans
      (isArchimedeanEquiv_iff_archimedeanClass_mk_eq.mp hqr))

/-- `IsArchimedeanEquiv` is an equivalence relation on `F`. -/
theorem isArchimedeanEquiv_equivalence : Equivalence (IsArchimedeanEquiv (F := F)) :=
  ⟨IsArchimedeanEquiv.refl, IsArchimedeanEquiv.symm, IsArchimedeanEquiv.trans⟩

/-- `IsArchimedeanEquiv` is invariant under absolute value on the left. -/
theorem isArchimedeanEquiv_abs_left (p q : F) :
    IsArchimedeanEquiv |p| q ↔ IsArchimedeanEquiv p q := by
  rw [isArchimedeanEquiv_iff_archimedeanClass_mk_eq,
    isArchimedeanEquiv_iff_archimedeanClass_mk_eq, ArchimedeanClass.mk_abs]

/-- `IsArchimedeanEquiv` is invariant under absolute value on the right. -/
theorem isArchimedeanEquiv_abs_right (p q : F) :
    IsArchimedeanEquiv p |q| ↔ IsArchimedeanEquiv p q := by
  rw [isArchimedeanEquiv_iff_archimedeanClass_mk_eq,
    isArchimedeanEquiv_iff_archimedeanClass_mk_eq, ArchimedeanClass.mk_abs]

/-- In any non-Archimedean ordered field `F`, there exists an element `C : F` satisfying
`0 < C`, `0 < 1 / C`, `1 / C ≪ 1`, and `1 ≪ C`. -/
theorem exists_infinitesimal_scale_of_not_archimedeanProperty
    (hNonArch : ¬ArchimedeanProperty F) :
    ∃ C : F, 0 < C ∧ 0 < 1 / C ∧ IsInfinitesimalRel (1 / C) 1 ∧ IsInfinitesimalRel 1 C := by
  rw [archimedeanProperty_def] at hNonArch; push Not at hNonArch
  obtain ⟨x₀, hx₀⟩ := hNonArch
  let C : F := x₀ + 1
  have h1_le : (1 : F) ≤ x₀ := by simpa using hx₀ 1 le_rfl
  have hC_pos : 0 < C := by dsimp [C]; linarith
  have hinv_pos : 0 < 1 / C := one_div_pos.mpr hC_pos
  have hnat_lt_C : ∀ n : ℕ, 1 ≤ n → (n : F) < C := fun n hn ↦ by
    have hle := hx₀ n hn; dsimp [C]; linarith
  refine ⟨C, hC_pos, hinv_pos, isInfinitesimalRel_iff.mpr fun n hn ↦ ?_,
    isInfinitesimalRel_iff.mpr fun n hn ↦ ?_⟩
  · rw [abs_of_pos hinv_pos, abs_one, mul_one_div]; exact (div_lt_one hC_pos).mpr (hnat_lt_C n hn)
  · rw [abs_one, mul_one, abs_of_pos hC_pos]; exact hnat_lt_C n hn

end ArchimedeanRelationsAlg

section NonArchimedeanTopology

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [TopologicalSpace F] [OrderTopology F]

/-- Every nonzero Archimedean equivalence class `{x : F | IsArchimedeanEquiv x q}` (`q ≠ 0`) is
open in the order topology of `F`. -/
theorem isOpen_archimedeanClass_of_ne_zero {q : F} (hq : q ≠ 0) :
    IsOpen {x : F | IsArchimedeanEquiv x q} := by
  rw [isOpen_iff_mem_nhds]
  intro p hpq
  have hp : p ≠ 0 := fun hp0 ↦ hq (isArchimedeanEquiv_zero_left.mp (hp0 ▸ hpq))
  have hp_pos : 0 < |p| := abs_pos.mpr hp
  have hp_mem : p ∈ Set.Ioo (p - |p| / 2) (p + |p| / 2) := ⟨by linarith, by linarith⟩
  refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds hp_mem) fun x ⟨hx1, hx2⟩ ↦ ?_
  refine (isArchimedeanEquiv_of_ne_zero_right hp |>.mpr ⟨2, 2, by decide, by decide, ?_, ?_⟩).trans
    hpq
  · push_cast
    rcases le_or_gt 0 p with hp0 | hp0 <;> rcases le_or_gt 0 x with hx0 | hx0 <;>
      simp only [abs_of_nonneg, abs_of_neg, *] at * <;> linarith
  · push_cast
    rcases le_or_gt 0 p with hp0 | hp0 <;> rcases le_or_gt 0 x with hx0 | hx0 <;>
      simp only [abs_of_nonneg, abs_of_neg, *] at * <;> linarith

/-- In any non-Archimedean ordered field `F`, choosing one representative from each nonzero
Archimedean class (and `0` at `0`) yields a function `f : F → F` and `C : F` with `0 < C`,
`0 < 1 / C`, `f 0 = 0`, `f` locally constant away from `0`, and for all `t ≠ 0`,
`(1 / C) * |t| ≪ |f t| ≪ C * |t|` and `(1 / C) * |t| < |f t| < C * |t|`. -/
theorem exists_nonArchimedean_pinch_counterexample (hNonArch : ¬ArchimedeanProperty F) :
    ∃ (f : F → F) (C : F), 0 < C ∧ 0 < 1 / C ∧ f 0 = 0 ∧
      (∀ t : F, t ≠ 0 → ∀ᶠ x in nhds t, f x = f t) ∧
      ∀ t : F, t ≠ 0 →
        IsInfinitesimalRel ((1 / C) * |t|) |f t| ∧
        IsInfinitesimalRel |f t| (C * |t|) ∧
        (1 / C) * |t| < |f t| ∧ |f t| < C * |t| := by
  obtain ⟨C, hC_pos, hinv_pos, hinf_inv, hinf_C⟩ :=
    exists_infinitesimal_scale_of_not_archimedeanProperty hNonArch
  let f : F → F := fun t ↦ (ArchimedeanClass.mk t).out
  have hf_equiv : ∀ t : F, IsArchimedeanEquiv t (f t) := fun t ↦
    isArchimedeanEquiv_iff_archimedeanClass_mk_eq.mpr
      (ArchimedeanClass.mk_out (ArchimedeanClass.mk t)).symm
  have hf_const : ∀ {x t : F}, IsArchimedeanEquiv x t → f x = f t := fun hxt ↦ by
    dsimp [f]; rw [isArchimedeanEquiv_iff_archimedeanClass_mk_eq.mp hxt]
  refine ⟨f, C, hC_pos, hinv_pos, ArchimedeanClass.out_top, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact Filter.eventually_of_mem
      ((isOpen_archimedeanClass_of_ne_zero ht).mem_nhds (IsArchimedeanEquiv.refl t))
      fun x hx ↦ hf_const hx
  · obtain ⟨m₀, n₀, hm₀, hn₀, hft_lt, ht_lt⟩ :=
      (isArchimedeanEquiv_of_ne_zero_left ht).mp (hf_equiv t)
    have ht_pos : 0 < |t| := abs_pos.mpr ht
    have hft_ne : f t ≠ 0 := fun h0 ↦ ht (isArchimedeanEquiv_zero_right.mp (h0 ▸ hf_equiv t))
    have hft_pos : 0 < |f t| := abs_pos.mpr hft_ne
    have hlow_inf : IsInfinitesimalRel ((1 / C) * |t|) |f t| :=
      isInfinitesimalRel_iff.mpr fun k hk ↦ by
        rw [abs_of_pos (mul_pos hinv_pos ht_pos), abs_abs]
        have hscale : ((k * m₀ : ℕ) : F) * C⁻¹ < 1 := by
          simpa [abs_of_pos hC_pos] using hinf_inv (k * m₀) (Nat.mul_pos hk hm₀)
        calc (k : F) * (1 / C * |t|)
            < (k : F) * (1 / C * ((m₀ : F) * |f t|)) :=
              mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ht_lt hinv_pos) (Nat.cast_pos.mpr hk)
          _ = (((k * m₀ : ℕ) : F) * C⁻¹) * |f t| := by push_cast; ring
          _ < 1 * |f t| := mul_lt_mul_of_pos_right hscale hft_pos
          _ = |f t| := one_mul _
    have hhigh_inf : IsInfinitesimalRel |f t| (C * |t|) :=
      isInfinitesimalRel_iff.mpr fun k hk ↦ by
        rw [abs_abs, abs_of_pos (mul_pos hC_pos ht_pos)]
        have hscale : ((k * n₀ : ℕ) : F) < C := by
          simpa [abs_of_pos hC_pos] using hinf_C (k * n₀) (Nat.mul_pos hk hn₀)
        calc (k : F) * |f t|
            < (k : F) * ((n₀ : F) * |t|) := mul_lt_mul_of_pos_left hft_lt (Nat.cast_pos.mpr hk)
          _ = ((k * n₀ : ℕ) : F) * |t| := by push_cast; ring
          _ < C * |t| := mul_lt_mul_of_pos_right hscale ht_pos
    have hlow : (1 / C) * |t| < |f t| := by
      have h1 := hlow_inf.lt_abs; rwa [abs_of_pos (mul_pos hinv_pos ht_pos), abs_abs] at h1
    have hhigh : |f t| < C * |t| := by
      have h1 := hhigh_inf.lt_abs; rwa [abs_abs, abs_of_pos (mul_pos hC_pos ht_pos)] at h1
    exact ⟨hlow_inf, hhigh_inf, hlow, hhigh⟩

/-- Every non-Archimedean ordered field fails `LimitOfDerivativesProperty`. -/
theorem not_limitOfDerivativesProperty_of_not_archimedeanProperty
    (hNonArch : ¬ArchimedeanProperty F) :
    ¬LimitOfDerivativesProperty F := by
  obtain ⟨f, C, _, hinv_pos, hf0, hloc, hbounds⟩ :=
    exists_nonArchimedean_pinch_counterexample hNonArch
  exact not_limitOfDerivativesProperty_of_locally_const_pinch
    (m := 1 / C) (M := C) hinv_pos hf0 hloc
    (fun t ht ↦ (hbounds t ht).2.2.1.le) (fun t ht ↦ (hbounds t ht).2.2.2.le)

/-- Every non-Archimedean ordered field fails `TaylorPeanoProperty`. -/
theorem not_taylorPeanoProperty_of_not_archimedeanProperty
    (hNonArch : ¬ArchimedeanProperty F) :
    ¬TaylorPeanoProperty F := by
  obtain ⟨f, C, _, hinv_pos, hf0, hloc, hbounds⟩ :=
    exists_nonArchimedean_pinch_counterexample hNonArch
  exact not_taylorPeanoProperty_of_locally_const_pinch
    (m := 1 / C) (M := C) hinv_pos hf0 hloc
    (fun t ht ↦ (hbounds t ht).2.2.1.le) (fun t ht ↦ (hbounds t ht).2.2.2.le)

end NonArchimedeanTopology

/-! ### 4. Main incompleteness implications: `(d) ⇒ (a)` and `(c) ⇒ (a)` -/

section MainImplications

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [TopologicalSpace F] [OrderTopology F]

/-- In any ordered field `F` equipped with its order topology, `LimitOfDerivativesProperty F`
implies `LeastUpperBoundProperty F`. -/
theorem limitOfDerivativesProperty_imp_leastUpperBoundProperty
    (h : LimitOfDerivativesProperty F) : LeastUpperBoundProperty F := by
  by_contra hNotLub
  by_cases hArch : ArchimedeanProperty F
  · exact not_limitOfDerivativesProperty_of_archimedean_not_lub hArch hNotLub h
  · exact not_limitOfDerivativesProperty_of_not_archimedeanProperty hArch h

/-- In any ordered field `F` equipped with its order topology, `TaylorPeanoProperty F` implies
`LeastUpperBoundProperty F`. -/
theorem taylorPeanoProperty_imp_leastUpperBoundProperty
    (h : TaylorPeanoProperty F) : LeastUpperBoundProperty F := by
  by_contra hNotLub
  by_cases hArch : ArchimedeanProperty F
  · exact not_taylorPeanoProperty_of_archimedean_not_lub hArch hNotLub h
  · exact not_taylorPeanoProperty_of_not_archimedeanProperty hArch h

end MainImplications

end Papers.arxiv_2505_23092
