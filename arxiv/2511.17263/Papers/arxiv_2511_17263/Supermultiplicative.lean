module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibtsam A. R. Alroily and Brahim Chaourar,
   "A super-multiplicative inequality for the number of finite unlabeled arbitrary and T_0
   topologies", arXiv:2511.17263 (v1), https://arxiv.org/abs/2511.17263v1. Original paper copyright
   (c) 2025 Ibtsam A. R. Alroily and Brahim Chaourar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2511_17263.FactorCancellation

/-!
# Super-Multiplicative Inequalities for Finite Labeled and Unlabeled Topologies

Canonical partition of `Fin (n + m)` into left and right ground sets, labeled and unlabeled
$w$-sum maps for arbitrary and $T_0$ topologies, injectivity of the unlabeled $w$-sum
$\varphi : \mathcal{T}(n) \times \mathcal{T}(m) \to \mathcal{T}(n + m)$, and super-multiplicative
and maximum-product inequalities for $f(n), T(n), f_0(n), T_0(n)$ for Ibtsam A. R. Alroily and
Brahim Chaourar, *A super-multiplicative inequality for the number of finite unlabeled arbitrary
and $T_0$ topologies* (`arXiv:2511.17263v1`).

In the maximum-product corollaries over $1 \le i \le n + m - 1$ (respectively $1 \le k \le n - 1$),
nonemptiness of the finite index interval is stated explicitly via `2 ≤ n + m` (respectively
`2 ≤ n`) using `Finset.sup'`.

## Main declarations

* **Canonical partition of `Fin (n + m)` and labeled $w$-sum**:
  - `Papers.arxiv_2511_17263.finLeftGround`, `Papers.arxiv_2511_17263.finLeftGroundEquiv`,
    `Papers.arxiv_2511_17263.finRightGround`, `Papers.arxiv_2511_17263.finRightGroundEquiv`,
    `Papers.arxiv_2511_17263.disjoint_finLeftGround_finRightGround`,
    `Papers.arxiv_2511_17263.finLeftGround_union_finRightGround`: canonical decomposition of
    `Fin (n + m)` into disjoint ground sets of sizes `n` and `m`.
  - `Papers.arxiv_2511_17263.isFiniteTopologyOn_wSum_finGround`,
    `Papers.arxiv_2511_17263.wSumLabeled`, `Papers.arxiv_2511_17263.isOpen_wSumLabeled_iff`,
    `Papers.arxiv_2511_17263.wSumLabeled_injective`,
    `Papers.arxiv_2511_17263.t0Space_wSumLabeled_iff`: labeled $w$-sum on `Fin (n + m)`,
    open-set characterization, injectivity, and $T_0$ equivalence.
  - `Papers.arxiv_2511_17263.wSumLabeledT0`, `Papers.arxiv_2511_17263.wSumLabeledT0_injective`:
    labeled $T_0$ $w$-sum and its injectivity.
* **Unlabeled $w$-sum $\varphi$ and injectivity**:
  - `Papers.arxiv_2511_17263.nonempty_homeomorph_wSumLabeled_iff`,
    `Papers.arxiv_2511_17263.wSumUnlabeled`, `Papers.arxiv_2511_17263.wSumUnlabeled_mk`,
    `Papers.arxiv_2511_17263.wSumUnlabeled_injective`: homeomorphism characterization of labeled
    $w$-sums, the unlabeled $w$-sum
    $\varphi : \mathcal{T}(n) \times \mathcal{T}(m) \to \mathcal{T}(n + m)$, and its injectivity.
  - `Papers.arxiv_2511_17263.wSumUnlabeledT0`, `Papers.arxiv_2511_17263.wSumUnlabeledT0_mk`,
    `Papers.arxiv_2511_17263.toUnlabeledTopology_wSumUnlabeledT0`,
    `Papers.arxiv_2511_17263.wSumUnlabeledT0_injective`: corresponding $T_0$ unlabeled $w$-sum
    and its injectivity.
* **Super-multiplicative and maximum-product inequalities**:
  - `Papers.arxiv_2511_17263.unlabeledTopologyCount_mul_le`,
    `Papers.arxiv_2511_17263.max_unlabeledTopologyCount_mul_le`,
    `Papers.arxiv_2511_17263.max_unlabeledTopologyCount_split_le`: super-multiplicative and
    recursive maximum-product bounds for $f(n)$.
  - `Papers.arxiv_2511_17263.labeledTopologyCount_mul_le`,
    `Papers.arxiv_2511_17263.max_labeledTopologyCount_mul_le`: super-multiplicative and
    maximum-product bounds for $T(n)$.
  - `Papers.arxiv_2511_17263.unlabeledT0TopologyCount_mul_le`,
    `Papers.arxiv_2511_17263.max_unlabeledT0TopologyCount_mul_le`: super-multiplicative and
    maximum-product bounds for $f_0(n)$.
  - `Papers.arxiv_2511_17263.labeledT0TopologyCount_mul_le`,
    `Papers.arxiv_2511_17263.max_labeledT0TopologyCount_mul_le`: super-multiplicative and
    maximum-product bounds for $T_0(n)$.

## Source correspondence

- `Axioms_TmnInequality.tex` (`arXiv:2511.17263v1`), Section 1
  (lines 54–56) and Section 3 (lines 200–232):
  - Section 1, lines 54–56 ($f(n) \ge \max_{1 \le k \le n - 1} f(k) f(n - k)$):
    `Papers.arxiv_2511_17263.max_unlabeledTopologyCount_split_le`.
  - Section 3, line 200 and `\label{WsumInjective}` (Theorem 3.2, lines 202–210):
    `Papers.arxiv_2511_17263.wSumUnlabeled`, `Papers.arxiv_2511_17263.wSumUnlabeled_injective`,
    `Papers.arxiv_2511_17263.wSumUnlabeledT0`,
    `Papers.arxiv_2511_17263.wSumUnlabeledT0_injective`.
  - `\label{Inequality}` (Corollary 3.3, lines 212–215):
    `Papers.arxiv_2511_17263.unlabeledTopologyCount_mul_le`,
    `Papers.arxiv_2511_17263.max_unlabeledTopologyCount_mul_le`.
  - `\label{labeledInequality}` (Corollary 3.4, lines 217–220):
    `Papers.arxiv_2511_17263.labeledTopologyCount_mul_le`,
    `Papers.arxiv_2511_17263.max_labeledTopologyCount_mul_le`.
  - `\label{Inequality}` for $T_0$ topologies (Corollary 3.5, lines 224–227):
    `Papers.arxiv_2511_17263.unlabeledT0TopologyCount_mul_le`,
    `Papers.arxiv_2511_17263.max_unlabeledT0TopologyCount_mul_le`.
  - `\label{labeledInequality}` for $T_0$ topologies (Corollary 3.6, lines 229–232):
    `Papers.arxiv_2511_17263.labeledT0TopologyCount_mul_le`,
    `Papers.arxiv_2511_17263.max_labeledT0TopologyCount_mul_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_17263

/-! ### 1. Canonical partition of `Fin (n + m)` and labeled $w$-sum -/

section LabeledWSum

private lemma isOpen_induced_equiv_iff {A B : Type*} (e : A ≃ B) (t : TopologicalSpace B)
    (U : Set A) : @IsOpen A (TopologicalSpace.induced e t) U ↔ @IsOpen B t (e.symm ⁻¹' U) := by
  rw [isOpen_induced_iff]
  refine ⟨fun ⟨V, hV, hpre⟩ ↦ ?_, fun hU ↦ ⟨e.symm ⁻¹' U, hU, by ext a; simp⟩⟩
  rwa [← hpre, show e.symm ⁻¹' (e ⁻¹' V) = V by ext b; simp]

private lemma induced_equiv_injective {A B : Type*} (e : A ≃ B) :
    Function.Injective fun t : TopologicalSpace B ↦ TopologicalSpace.induced e t := fun t₁ t₂ h ↦
  TopologicalSpace.ext_iff.mpr fun V ↦ by
    have hV := TopologicalSpace.ext_iff.mp h (e ⁻¹' V)
    simpa only [isOpen_induced_equiv_iff, show e.symm ⁻¹' (e ⁻¹' V) = V by ext b; simp] using hV

private def inducedHomeomorph {A B : Type*} (e : A ≃ B) (t : TopologicalSpace B) :
    @Homeomorph A B (TopologicalSpace.induced e t) t := by
  let _ := TopologicalSpace.induced e t
  exact { toEquiv := e
          continuous_toFun := continuous_def.mpr fun V hV ↦ (isOpen_induced_equiv_iff e t _).mpr
            ((show e.symm ⁻¹' (e ⁻¹' V) = V by ext b; simp).symm ▸ hV)
          continuous_invFun := continuous_def.mpr fun U ↦ (isOpen_induced_equiv_iff e t U).mp }

/-- Left ground subset `{i : Fin (n + m) | i.val < n}` of cardinality `n` inside `Fin (n + m)`. -/
def finLeftGround (n m : ℕ) : Set (Fin (n + m)) := {i | i.val < n}

theorem finLeftGround_def (n m : ℕ) : finLeftGround n m = {i | i.val < n} := by rfl

@[simp, grind =] theorem mem_finLeftGround_iff {n m : ℕ} {i : Fin (n + m)} :
    i ∈ finLeftGround n m ↔ i.val < n := Iff.rfl

/-- The left ground subset `finLeftGround n m` is finite. -/
theorem finite_finLeftGround (n m : ℕ) : (finLeftGround n m).Finite := Set.toFinite _

/-- Canonical equivalence between `↥(finLeftGround n m)` and `Fin n`. -/
def finLeftGroundEquiv (n m : ℕ) : ↥(finLeftGround n m) ≃ Fin n where
  toFun x := ⟨x.1.val, mem_finLeftGround_iff.mp x.2⟩
  invFun i := ⟨Fin.castAdd m i, mem_finLeftGround_iff.mpr (by simp)⟩
  left_inv x := Subtype.ext (Fin.ext rfl)
  right_inv i := Fin.ext rfl

@[simp] theorem val_finLeftGroundEquiv_apply (n m : ℕ) (x : ↥(finLeftGround n m)) :
    (finLeftGroundEquiv n m x).val = x.1.val := by rfl

@[simp] theorem coe_finLeftGroundEquiv_symm_apply (n m : ℕ) (i : Fin n) :
    ((finLeftGroundEquiv n m).symm i : Fin (n + m)) = Fin.castAdd m i := by rfl

@[simp] theorem ncard_finLeftGround (n m : ℕ) : (finLeftGround n m).ncard = n := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (finLeftGroundEquiv n m), Nat.card_fin]

/-- Right ground subset `{i : Fin (n + m) | n ≤ i.val}` of cardinality `m` inside `Fin (n + m)`. -/
def finRightGround (n m : ℕ) : Set (Fin (n + m)) := {i | n ≤ i.val}

theorem finRightGround_def (n m : ℕ) : finRightGround n m = {i | n ≤ i.val} := by rfl

@[simp, grind =] theorem mem_finRightGround_iff {n m : ℕ} {i : Fin (n + m)} :
    i ∈ finRightGround n m ↔ n ≤ i.val := Iff.rfl

/-- The right ground subset `finRightGround n m` is finite. -/
theorem finite_finRightGround (n m : ℕ) : (finRightGround n m).Finite := Set.toFinite _

/-- Canonical equivalence between `↥(finRightGround n m)` and `Fin m`. -/
def finRightGroundEquiv (n m : ℕ) : ↥(finRightGround n m) ≃ Fin m where
  toFun x := ⟨x.1.val - n, by have := x.1.isLt; have := mem_finRightGround_iff.mp x.2; omega⟩
  invFun j := ⟨Fin.natAdd n j, mem_finRightGround_iff.mpr (by simp)⟩
  left_inv x := Subtype.ext (Fin.ext (by
    have := mem_finRightGround_iff.mp x.2; simp only [Fin.val_natAdd]; omega))
  right_inv j := Fin.ext (by simp only [Fin.val_natAdd]; omega)

@[simp] theorem val_finRightGroundEquiv_apply (n m : ℕ) (x : ↥(finRightGround n m)) :
    (finRightGroundEquiv n m x).val = x.1.val - n := by rfl

@[simp] theorem coe_finRightGroundEquiv_symm_apply (n m : ℕ) (j : Fin m) :
    ((finRightGroundEquiv n m).symm j : Fin (n + m)) = Fin.natAdd n j := by rfl

@[simp] theorem ncard_finRightGround (n m : ℕ) : (finRightGround n m).ncard = m := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (finRightGroundEquiv n m), Nat.card_fin]

/-- The canonical left and right ground subsets of `Fin (n + m)` are disjoint. -/
theorem disjoint_finLeftGround_finRightGround (n m : ℕ) :
    Disjoint (finLeftGround n m) (finRightGround n m) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    rw [mem_finLeftGround_iff] at h₁; rw [mem_finRightGround_iff] at h₂; omega

/-- The canonical left and right ground subsets cover `Fin (n + m)`. -/
theorem finLeftGround_union_finRightGround (n m : ℕ) :
    finLeftGround n m ∪ finRightGround n m = Set.univ :=
  Set.ext fun _ ↦ by
    simp only [Set.mem_union, mem_finLeftGround_iff, mem_finRightGround_iff, Set.mem_univ, iff_true]
    omega

/-- The $w$-sum of the ground-set open families induced by `t₁` on `finLeftGround n m` and `t₂` on
`finRightGround n m` is a finite topology on `Set.univ : Set (Fin (n + m))`. -/
theorem isFiniteTopologyOn_wSum_finGround {n m : ℕ}
    (t₁ : TopologicalSpace (Fin n)) (t₂ : TopologicalSpace (Fin m)) :
    IsFiniteTopologyOn (Set.univ : Set (Fin (n + m)))
      (wSum (finLeftGround n m)
        (opensOnGround (finLeftGround n m)
          (TopologicalSpace.induced (finLeftGroundEquiv n m) t₁))
        (opensOnGround (finRightGround n m)
          (TopologicalSpace.induced (finRightGroundEquiv n m) t₂))) := by
  rw [← finLeftGround_union_finRightGround n m]
  exact (isFiniteTopologyOn_opensOnGround (finite_finLeftGround n m)
      (TopologicalSpace.induced (finLeftGroundEquiv n m) t₁)).wSum
    (isFiniteTopologyOn_opensOnGround (finite_finRightGround n m)
      (TopologicalSpace.induced (finRightGroundEquiv n m) t₂))

/-- Labeled $w$-sum of topologies `t₁` on `Fin n` and `t₂` on `Fin m`, constructed on `Fin (n + m)`
by transporting `t₁` to `finLeftGround n m` and `t₂` to `finRightGround n m`, forming their
ground-set `wSum`, and transporting along `Equiv.Set.univ (Fin (n + m))`. -/
@[instance_reducible]
def wSumLabeled {n m : ℕ} (t₁ : TopologicalSpace (Fin n))
    (t₂ : TopologicalSpace (Fin m)) : TopologicalSpace (Fin (n + m)) :=
  TopologicalSpace.induced (Equiv.Set.univ (Fin (n + m))).symm
    (isFiniteTopologyOn_wSum_finGround t₁ t₂).toTopologicalSpace

theorem wSumLabeled_def {n m : ℕ} (t₁ : TopologicalSpace (Fin n))
    (t₂ : TopologicalSpace (Fin m)) :
    wSumLabeled t₁ t₂ =
      TopologicalSpace.induced (Equiv.Set.univ (Fin (n + m))).symm
        (isFiniteTopologyOn_wSum_finGround t₁ t₂).toTopologicalSpace := by rfl

private lemma isOpen_wSumLabeled_iff_mem_wSum {n m : ℕ}
    (t₁ : TopologicalSpace (Fin n)) (t₂ : TopologicalSpace (Fin m))
    (U : Set (Fin (n + m))) :
    @IsOpen (Fin (n + m)) (wSumLabeled t₁ t₂) U ↔
      U ∈ wSum (finLeftGround n m)
        (opensOnGround (finLeftGround n m)
          (TopologicalSpace.induced (finLeftGroundEquiv n m) t₁))
        (opensOnGround (finRightGround n m)
          (TopologicalSpace.induced (finRightGroundEquiv n m) t₂)) := by
  rw [wSumLabeled_def, isOpen_induced_equiv_iff]
  have hpre : (Equiv.Set.univ (Fin (n + m))).symm.symm ⁻¹' U = ((↑) ⁻¹' U) := rfl
  rw [hpre,
    isOpen_preimage_toTopologicalSpace_iff (isFiniteTopologyOn_wSum_finGround t₁ t₂)
      (Set.subset_univ U)]

/-- Characterization of open sets in `wSumLabeled t₁ t₂`: a subset `U ⊆ Fin (n + m)` is open if
and only if either `U` is contained in `finLeftGround n m` with open preimage in `t₁`, or `U`
contains `finLeftGround n m` with open right-block preimage in `t₂`. -/
theorem isOpen_wSumLabeled_iff {n m : ℕ}
    (t₁ : TopologicalSpace (Fin n)) (t₂ : TopologicalSpace (Fin m))
    (U : Set (Fin (n + m))) :
    @IsOpen (Fin (n + m)) (wSumLabeled t₁ t₂) U ↔
      (U ⊆ finLeftGround n m ∧ @IsOpen (Fin n) t₁ (Fin.castAdd m ⁻¹' U)) ∨
        (finLeftGround n m ⊆ U ∧ @IsOpen (Fin m) t₂ (Fin.natAdd n ⁻¹' U)) := by
  rw [isOpen_wSumLabeled_iff_mem_wSum, mem_wSum_iff]
  refine or_congr ?_ ?_
  · rw [mem_opensOnGround_iff, isOpen_induced_equiv_iff]
    rfl
  · rw [mem_invShiftTopology_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨B, hB, rfl⟩
      rw [mem_opensOnGround_iff, isOpen_induced_equiv_iff] at hB
      refine ⟨Set.subset_union_right, ?_⟩
      have hpre : Fin.natAdd n ⁻¹' (B ∪ finLeftGround n m) =
          (finRightGroundEquiv n m).symm ⁻¹' ((↑) ⁻¹' B) := by
        ext j
        simp only [Set.mem_preimage, Set.mem_union, coe_finRightGroundEquiv_symm_apply,
          mem_finLeftGround_iff, Fin.val_natAdd]
        exact ⟨fun h ↦ h.resolve_right (by omega), Or.inl⟩
      rw [hpre]
      exact hB.2
    · rintro ⟨hsub, hOpen⟩
      refine ⟨U ∩ finRightGround n m, ?_, ?_⟩
      · rw [mem_opensOnGround_iff, isOpen_induced_equiv_iff]
        refine ⟨Set.inter_subset_right, ?_⟩
        have hpre : (finRightGroundEquiv n m).symm ⁻¹' ((↑) ⁻¹' (U ∩ finRightGround n m)) =
            Fin.natAdd n ⁻¹' U := by
          ext j
          simp only [Set.mem_preimage, Set.mem_inter_iff, coe_finRightGroundEquiv_symm_apply,
            mem_finRightGround_iff, Fin.val_natAdd]
          exact ⟨And.left, fun hj ↦ ⟨hj, Nat.le_add_right n j.val⟩⟩
        rw [hpre]
        exact hOpen
      · ext i
        simp only [Set.mem_union, Set.mem_inter_iff]
        refine ⟨fun h ↦ h.elim And.left fun hi ↦ hsub hi, fun hiU ↦ ?_⟩
        have huniv : i ∈ finLeftGround n m ∪ finRightGround n m := by
          rw [finLeftGround_union_finRightGround]
          exact Set.mem_univ i
        exact huniv.elim Or.inr fun hiR ↦ Or.inl ⟨hiU, hiR⟩

/-- The labeled $w$-sum operation `(t₁, t₂) ↦ wSumLabeled t₁ t₂` is injective. -/
theorem wSumLabeled_injective (n m : ℕ) :
    Function.Injective (Function.uncurry (@wSumLabeled n m)) := by
  rintro ⟨t₁, t₂⟩ ⟨t₁', t₂'⟩ hEq
  let hL (t : TopologicalSpace (Fin n)) := isFiniteTopologyOn_opensOnGround
    (finite_finLeftGround n m) (TopologicalSpace.induced (finLeftGroundEquiv n m) t)
  let hR (t : TopologicalSpace (Fin m)) := isFiniteTopologyOn_opensOnGround
    (finite_finRightGround n m) (TopologicalSpace.induced (finRightGroundEquiv n m) t)
  have hUniv : (isFiniteTopologyOn_wSum_finGround t₁ t₂).toTopologicalSpace =
      (isFiniteTopologyOn_wSum_finGround t₁' t₂').toTopologicalSpace :=
    induced_equiv_injective (Equiv.Set.univ (Fin (n + m))).symm hEq
  have hWSum := congrArg (opensOnGround Set.univ) hUniv
  rw [opensOnGround_toTopologicalSpace, opensOnGround_toTopologicalSpace] at hWSum
  have hd := disjoint_finLeftGround_finRightGround n m
  have hrec₁ := wSum_inter_and_shift_eq (hL t₁) (hR t₂) hd
  have hrec₂ := wSum_inter_and_shift_eq (hL t₁') (hR t₂') hd
  have hOpens₁ := (hrec₁.1.symm.trans (congrArg (interTopology · _) hWSum)).trans hrec₂.1
  have hOpens₂ := (hrec₁.2.symm.trans (congrArg (shiftTopology · _) hWSum)).trans hrec₂.2
  exact Prod.ext
    (induced_equiv_injective (finLeftGroundEquiv n m)
      ((finiteTopologyOnEquiv (finite_finLeftGround n m)).symm.injective
        (Subtype.ext (by simp only [coe_finiteTopologyOnEquiv_symm_apply]; exact hOpens₁))))
    (induced_equiv_injective (finRightGroundEquiv n m)
      ((finiteTopologyOnEquiv (finite_finRightGround n m)).symm.injective
        (Subtype.ext (by simp only [coe_finiteTopologyOnEquiv_symm_apply]; exact hOpens₂))))

private lemma t0Space_induced_equiv_iff {A B : Type*} (e : A ≃ B) (t : TopologicalSpace B) :
    @T0Space A (TopologicalSpace.induced e t) ↔ @T0Space B t := by
  let _ := t
  let _ := TopologicalSpace.induced e t
  let h := inducedHomeomorph e t
  exact ⟨fun hA ↦ by have := hA; exact h.t0Space,
    fun hB ↦ by have := hB; exact h.symm.t0Space⟩

@[simp] theorem t0Space_wSumLabeled_iff {n m : ℕ}
    (t₁ : TopologicalSpace (Fin n)) (t₂ : TopologicalSpace (Fin m)) :
    @T0Space (Fin (n + m)) (wSumLabeled t₁ t₂) ↔
      @T0Space (Fin n) t₁ ∧ @T0Space (Fin m) t₂ := by
  rw [wSumLabeled_def, t0Space_induced_equiv_iff,
    ← isT0TopologyOn_iff_t0Space (isFiniteTopologyOn_wSum_finGround t₁ t₂),
    ← finLeftGround_union_finRightGround n m,
    isT0TopologyOn_wSum_iff
      (isFiniteTopologyOn_opensOnGround (finite_finLeftGround n m) _)
      (isFiniteTopologyOn_opensOnGround (finite_finRightGround n m) _)
      (disjoint_finLeftGround_finRightGround n m),
    isT0TopologyOn_opensOnGround_iff (finite_finLeftGround n m),
    isT0TopologyOn_opensOnGround_iff (finite_finRightGround n m),
    t0Space_induced_equiv_iff, t0Space_induced_equiv_iff]

/-- Labeled $T_0$ $w$-sum combining labeled $T_0$ topologies on `Fin n` and `Fin m` into a labeled
$T_0$ topology on `Fin (n + m)`. -/
def wSumLabeledT0 {n m : ℕ} :
    {t : TopologicalSpace (Fin n) // @T0Space (Fin n) t} ×
      {t : TopologicalSpace (Fin m) // @T0Space (Fin m) t} →
    {t : TopologicalSpace (Fin (n + m)) // @T0Space (Fin (n + m)) t} :=
  fun p ↦ ⟨wSumLabeled p.1.1 p.2.1, (t0Space_wSumLabeled_iff p.1.1 p.2.1).mpr ⟨p.1.2, p.2.2⟩⟩

theorem wSumLabeledT0_def {n m : ℕ}
    (p : {t : TopologicalSpace (Fin n) // @T0Space (Fin n) t} ×
      {t : TopologicalSpace (Fin m) // @T0Space (Fin m) t}) :
    wSumLabeledT0 p =
      ⟨wSumLabeled p.1.1 p.2.1, (t0Space_wSumLabeled_iff p.1.1 p.2.1).mpr ⟨p.1.2, p.2.2⟩⟩ := by
  rfl

@[simp] theorem coe_wSumLabeledT0 {n m : ℕ}
    (p : {t : TopologicalSpace (Fin n) // @T0Space (Fin n) t} ×
      {t : TopologicalSpace (Fin m) // @T0Space (Fin m) t}) :
    (wSumLabeledT0 p).1 = wSumLabeled p.1.1 p.2.1 := by rfl

/-- The labeled $T_0$ $w$-sum `wSumLabeledT0` is injective. -/
theorem wSumLabeledT0_injective (n m : ℕ) : Function.Injective (@wSumLabeledT0 n m) := by
  rintro ⟨t₁, t₂⟩ ⟨t₁', t₂'⟩ h
  have hval : Function.uncurry (@wSumLabeled n m) (t₁.1, t₂.1) =
      Function.uncurry (@wSumLabeled n m) (t₁'.1, t₂'.1) :=
    congrArg Subtype.val h
  have hprod := wSumLabeled_injective n m hval
  exact Prod.ext (Subtype.ext (Prod.ext_iff.mp hprod).1) (Subtype.ext (Prod.ext_iff.mp hprod).2)

end LabeledWSum

/-! ### 2. Unlabeled $w$-sum $\varphi$ and injectivity -/

section UnlabeledWSum

private lemma nonempty_homeomorph_induced_equiv_iff {A B : Type*} (e : A ≃ B)
    (t₁ t₂ : TopologicalSpace B) :
    Nonempty (@Homeomorph A A (TopologicalSpace.induced e t₁) (TopologicalSpace.induced e t₂)) ↔
      Nonempty (@Homeomorph B B t₁ t₂) := by
  let s₁ := TopologicalSpace.induced e t₁
  let s₂ := TopologicalSpace.induced e t₂
  let h₁ := inducedHomeomorph e t₁
  let h₂ := inducedHomeomorph e t₂
  exact ⟨fun ⟨φ⟩ ↦ ⟨@Homeomorph.trans B A B t₁ s₂ t₂
      (@Homeomorph.trans B A A t₁ s₁ s₂ (@Homeomorph.symm A B s₁ t₁ h₁) φ) h₂⟩,
    fun ⟨ψ⟩ ↦ ⟨@Homeomorph.trans A B A s₁ t₂ s₂
      (@Homeomorph.trans A B B s₁ t₁ t₂ h₁ ψ) (@Homeomorph.symm A B s₂ t₂ h₂)⟩⟩

private lemma areHomeomorphicTopologies_opensOnGround_induced_iff {α B : Type*} {E : Set α}
    (hE : E.Finite) (e : ↥E ≃ B) (t₁ t₂ : TopologicalSpace B) :
    AreHomeomorphicTopologies E (opensOnGround E (TopologicalSpace.induced e t₁))
        E (opensOnGround E (TopologicalSpace.induced e t₂)) ↔
      Nonempty (@Homeomorph B B t₁ t₂) := by
  rw [areHomeomorphicTopologies_iff_nonempty_homeomorph
      (isFiniteTopologyOn_opensOnGround hE _) (isFiniteTopologyOn_opensOnGround hE _),
    toTopologicalSpace_opensOnGround hE _, toTopologicalSpace_opensOnGround hE _,
    nonempty_homeomorph_induced_equiv_iff e t₁ t₂]

/-- Two labeled $w$-sums `wSumLabeled t₁ t₂` and `wSumLabeled t₁' t₂'` on `Fin (n + m)` are
homeomorphic if and only if `t₁` is homeomorphic to `t₁'` and `t₂` is homeomorphic to `t₂'`. -/
theorem nonempty_homeomorph_wSumLabeled_iff {n m : ℕ}
    (t₁ t₁' : TopologicalSpace (Fin n)) (t₂ t₂' : TopologicalSpace (Fin m)) :
    Nonempty (@Homeomorph (Fin (n + m)) (Fin (n + m))
        (wSumLabeled t₁ t₂) (wSumLabeled t₁' t₂')) ↔
      Nonempty (@Homeomorph (Fin n) (Fin n) t₁ t₁') ∧
        Nonempty (@Homeomorph (Fin m) (Fin m) t₂ t₂') := by
  rw [wSumLabeled_def, wSumLabeled_def,
    nonempty_homeomorph_induced_equiv_iff (Equiv.Set.univ (Fin (n + m))).symm,
    ← areHomeomorphicTopologies_iff_nonempty_homeomorph
      (isFiniteTopologyOn_wSum_finGround t₁ t₂) (isFiniteTopologyOn_wSum_finGround t₁' t₂'),
    ← finLeftGround_union_finRightGround n m,
    ← areHomeomorphicTopologies_opensOnGround_induced_iff
      (finite_finLeftGround n m) (finLeftGroundEquiv n m) t₁ t₁',
    ← areHomeomorphicTopologies_opensOnGround_induced_iff
      (finite_finRightGround n m) (finRightGroundEquiv n m) t₂ t₂']
  let hL (t : TopologicalSpace (Fin n)) := isFiniteTopologyOn_opensOnGround
    (finite_finLeftGround n m) (TopologicalSpace.induced (finLeftGroundEquiv n m) t)
  let hR (t : TopologicalSpace (Fin m)) := isFiniteTopologyOn_opensOnGround
    (finite_finRightGround n m) (TopologicalSpace.induced (finRightGroundEquiv n m) t)
  have hd := disjoint_finLeftGround_finRightGround n m
  exact ⟨areHomeomorphicTopologies_factors_of_wSum (hL t₁) (hR t₂) hd (hL t₁') (hR t₂') hd rfl,
    fun ⟨h₁, h₂⟩ ↦ AreHomeomorphicTopologies.wSum (hL t₁) (hR t₂) hd (hL t₁') (hR t₂') hd h₁ h₂⟩

/-- Unlabeled $w$-sum $\varphi : \mathcal{T}(n) \times \mathcal{T}(m) \to \mathcal{T}(n + m)$
mapping a pair of homeomorphism classes of topologies on `Fin n` and `Fin m` to the homeomorphism
class of their $w$-sum on `Fin (n + m)`. -/
def wSumUnlabeled {n m : ℕ} :
    UnlabeledTopology n × UnlabeledTopology m → UnlabeledTopology (n + m) :=
  fun p ↦ UnlabeledTopology.lift₂ (fun t₁ t₂ ↦ UnlabeledTopology.mk (wSumLabeled t₁ t₂))
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ UnlabeledTopology.mk_eq_mk_iff.mpr
      ((nonempty_homeomorph_wSumLabeled_iff a₁ a₂ b₁ b₂).mpr ⟨h₁, h₂⟩))
    p.1 p.2

theorem wSumUnlabeled_def {n m : ℕ} (p : UnlabeledTopology n × UnlabeledTopology m) :
    wSumUnlabeled p =
      UnlabeledTopology.lift₂ (fun t₁ t₂ ↦ UnlabeledTopology.mk (wSumLabeled t₁ t₂))
        (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ UnlabeledTopology.mk_eq_mk_iff.mpr
          ((nonempty_homeomorph_wSumLabeled_iff a₁ a₂ b₁ b₂).mpr ⟨h₁, h₂⟩))
        p.1 p.2 := by rfl

@[simp, grind =] theorem wSumUnlabeled_mk {n m : ℕ}
    (t₁ : TopologicalSpace (Fin n)) (t₂ : TopologicalSpace (Fin m)) :
    wSumUnlabeled (UnlabeledTopology.mk t₁, UnlabeledTopology.mk t₂) =
      UnlabeledTopology.mk (wSumLabeled t₁ t₂) := by
  rw [wSumUnlabeled_def, UnlabeledTopology.lift₂_mk]

/-- The unlabeled $w$-sum $\varphi : \mathcal{T}(n) \times \mathcal{T}(m) \to \mathcal{T}(n + m)$
is injective. -/
theorem wSumUnlabeled_injective (n m : ℕ) : Function.Injective (@wSumUnlabeled n m) := by
  rintro ⟨q₁, q₂⟩ ⟨q₁', q₂'⟩ h
  induction q₁ using UnlabeledTopology.ind with | _ t₁ => ?_
  induction q₂ using UnlabeledTopology.ind with | _ t₂ => ?_
  induction q₁' using UnlabeledTopology.ind with | _ t₁' => ?_
  induction q₂' using UnlabeledTopology.ind with | _ t₂' => ?_
  rw [wSumUnlabeled_mk, wSumUnlabeled_mk, UnlabeledTopology.mk_eq_mk_iff,
    nonempty_homeomorph_wSumLabeled_iff] at h
  exact Prod.ext (UnlabeledTopology.mk_eq_mk_iff.mpr h.1)
    (UnlabeledTopology.mk_eq_mk_iff.mpr h.2)

/-- Unlabeled $T_0$ $w$-sum mapping homeomorphism classes of $T_0$ topologies on `Fin n` and
`Fin m` to the homeomorphism class of their $w$-sum on `Fin (n + m)`. -/
def wSumUnlabeledT0 {n m : ℕ} :
    UnlabeledT0Topology n × UnlabeledT0Topology m → UnlabeledT0Topology (n + m) :=
  fun p ↦ UnlabeledT0Topology.lift₂
    (fun t₁ t₂ ↦ UnlabeledT0Topology.mk (wSumLabeledT0 (t₁, t₂)))
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ UnlabeledT0Topology.mk_eq_mk_iff.mpr (by
      rw [coe_wSumLabeledT0, coe_wSumLabeledT0]
      exact (nonempty_homeomorph_wSumLabeled_iff a₁.1 a₂.1 b₁.1 b₂.1).mpr ⟨h₁, h₂⟩))
    p.1 p.2

theorem wSumUnlabeledT0_def {n m : ℕ}
    (p : UnlabeledT0Topology n × UnlabeledT0Topology m) :
    wSumUnlabeledT0 p =
      UnlabeledT0Topology.lift₂
        (fun t₁ t₂ ↦ UnlabeledT0Topology.mk (wSumLabeledT0 (t₁, t₂)))
        (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ UnlabeledT0Topology.mk_eq_mk_iff.mpr (by
          rw [coe_wSumLabeledT0, coe_wSumLabeledT0]
          exact (nonempty_homeomorph_wSumLabeled_iff a₁.1 a₂.1 b₁.1 b₂.1).mpr ⟨h₁, h₂⟩))
        p.1 p.2 := by rfl

@[simp, grind =] theorem wSumUnlabeledT0_mk {n m : ℕ}
    (t₁ : {t : TopologicalSpace (Fin n) // @T0Space (Fin n) t})
    (t₂ : {t : TopologicalSpace (Fin m) // @T0Space (Fin m) t}) :
    wSumUnlabeledT0 (UnlabeledT0Topology.mk t₁, UnlabeledT0Topology.mk t₂) =
      UnlabeledT0Topology.mk (wSumLabeledT0 (t₁, t₂)) := by
  rw [wSumUnlabeledT0_def, UnlabeledT0Topology.lift₂_mk]

@[simp] theorem toUnlabeledTopology_wSumUnlabeledT0 {n m : ℕ}
    (p : UnlabeledT0Topology n × UnlabeledT0Topology m) :
    UnlabeledT0Topology.toUnlabeledTopology (wSumUnlabeledT0 p) =
      wSumUnlabeled (UnlabeledT0Topology.toUnlabeledTopology p.1,
        UnlabeledT0Topology.toUnlabeledTopology p.2) := by
  rcases p with ⟨q₁, q₂⟩
  induction q₁ using UnlabeledT0Topology.ind with | _ t₁ => ?_
  induction q₂ using UnlabeledT0Topology.ind with | _ t₂ => ?_
  simp only [wSumUnlabeledT0_mk, UnlabeledT0Topology.toUnlabeledTopology_mk, coe_wSumLabeledT0,
    wSumUnlabeled_mk]

/-- The unlabeled $T_0$ $w$-sum `wSumUnlabeledT0` is injective. -/
theorem wSumUnlabeledT0_injective (n m : ℕ) : Function.Injective (@wSumUnlabeledT0 n m) := by
  rintro ⟨q₁, q₂⟩ ⟨q₁', q₂'⟩ h
  have hU := congrArg UnlabeledT0Topology.toUnlabeledTopology h
  rw [toUnlabeledTopology_wSumUnlabeledT0, toUnlabeledTopology_wSumUnlabeledT0] at hU
  have hp := Prod.ext_iff.mp (wSumUnlabeled_injective n m hU)
  exact Prod.ext (UnlabeledT0Topology.toUnlabeledTopology_injective n hp.1)
    (UnlabeledT0Topology.toUnlabeledTopology_injective m hp.2)

end UnlabeledWSum

/-! ### 3. Super-multiplicative and maximum-product inequalities -/

section Inequalities

private lemma sup_icc_mul_le {g : ℕ → ℕ} (hmul : ∀ a b, g a * g b ≤ g (a + b)) {n m : ℕ}
    (h : 2 ≤ n + m) :
    (Finset.Icc 1 (n + m - 1)).sup' (Finset.nonempty_Icc.mpr (by omega))
      (fun i ↦ g i * g (m + n - i)) ≤ g (n + m) := by
  refine Finset.sup'_le _ _ fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hsum : i + (m + n - i) = n + m := by omega
  simpa only [hsum] using hmul i (m + n - i)

/-- Super-multiplicative inequality $f(n) f(m) \le f(n + m)$ for the number of unlabeled topologies
on `n` and `m` points. -/
theorem unlabeledTopologyCount_mul_le (n m : ℕ) :
    unlabeledTopologyCount n * unlabeledTopologyCount m ≤ unlabeledTopologyCount (n + m) := by
  rw [unlabeledTopologyCount_def, unlabeledTopologyCount_def, unlabeledTopologyCount_def,
    ← Nat.card_prod]
  exact Nat.card_le_card_of_injective wSumUnlabeled (wSumUnlabeled_injective n m)

/-- Maximum-product lower bound
$\max_{1 \le i \le n + m - 1} f(i) f(m + n - i) \le f(n + m)$ for unlabeled topologies when
`2 ≤ n + m`. -/
theorem max_unlabeledTopologyCount_mul_le {n m : ℕ} (h : 2 ≤ n + m) :
    (Finset.Icc 1 (n + m - 1)).sup' (Finset.nonempty_Icc.mpr (by omega))
      (fun i ↦ unlabeledTopologyCount i * unlabeledTopologyCount (m + n - i)) ≤
        unlabeledTopologyCount (n + m) :=
  sup_icc_mul_le unlabeledTopologyCount_mul_le h

/-- Single-parameter maximum-product lower bound
$\max_{1 \le k \le n - 1} f(k) f(n - k) \le f(n)$ for unlabeled topologies when `2 ≤ n`. -/
theorem max_unlabeledTopologyCount_split_le {n : ℕ} (hn : 2 ≤ n) :
    (Finset.Icc 1 (n - 1)).sup' (Finset.nonempty_Icc.mpr (by omega))
      (fun k ↦ unlabeledTopologyCount k * unlabeledTopologyCount (n - k)) ≤
        unlabeledTopologyCount n := by
  simpa only [Nat.zero_add, Nat.add_zero] using
    max_unlabeledTopologyCount_mul_le (n := n) (m := 0) (by omega)

/-- Super-multiplicative inequality $T(n) T(m) \le T(n + m)$ for the number of labeled topologies
on `n` and `m` points. -/
theorem labeledTopologyCount_mul_le (n m : ℕ) :
    labeledTopologyCount n * labeledTopologyCount m ≤ labeledTopologyCount (n + m) := by
  rw [labeledTopologyCount_def, labeledTopologyCount_def, labeledTopologyCount_def,
    ← Nat.card_prod]
  exact Nat.card_le_card_of_injective _ (wSumLabeled_injective n m)

/-- Maximum-product lower bound
$\max_{1 \le i \le n + m - 1} T(i) T(m + n - i) \le T(n + m)$ for labeled topologies when
`2 ≤ n + m`. -/
theorem max_labeledTopologyCount_mul_le {n m : ℕ} (h : 2 ≤ n + m) :
    (Finset.Icc 1 (n + m - 1)).sup' (Finset.nonempty_Icc.mpr (by omega))
      (fun i ↦ labeledTopologyCount i * labeledTopologyCount (m + n - i)) ≤
        labeledTopologyCount (n + m) :=
  sup_icc_mul_le labeledTopologyCount_mul_le h

/-- Super-multiplicative inequality $f_0(n) f_0(m) \le f_0(n + m)$ for the number of unlabeled
$T_0$ topologies on `n` and `m` points. -/
theorem unlabeledT0TopologyCount_mul_le (n m : ℕ) :
    unlabeledT0TopologyCount n * unlabeledT0TopologyCount m ≤
      unlabeledT0TopologyCount (n + m) := by
  rw [unlabeledT0TopologyCount_def, unlabeledT0TopologyCount_def, unlabeledT0TopologyCount_def,
    ← Nat.card_prod]
  exact Nat.card_le_card_of_injective wSumUnlabeledT0 (wSumUnlabeledT0_injective n m)

/-- Maximum-product lower bound
$\max_{1 \le i \le n + m - 1} f_0(i) f_0(m + n - i) \le f_0(n + m)$ for unlabeled $T_0$ topologies
when `2 ≤ n + m`. -/
theorem max_unlabeledT0TopologyCount_mul_le {n m : ℕ} (h : 2 ≤ n + m) :
    (Finset.Icc 1 (n + m - 1)).sup' (Finset.nonempty_Icc.mpr (by omega))
      (fun i ↦ unlabeledT0TopologyCount i * unlabeledT0TopologyCount (m + n - i)) ≤
        unlabeledT0TopologyCount (n + m) :=
  sup_icc_mul_le unlabeledT0TopologyCount_mul_le h

/-- Super-multiplicative inequality $T_0(n) T_0(m) \le T_0(n + m)$ for the number of labeled $T_0$
topologies on `n` and `m` points. -/
theorem labeledT0TopologyCount_mul_le (n m : ℕ) :
    labeledT0TopologyCount n * labeledT0TopologyCount m ≤ labeledT0TopologyCount (n + m) := by
  rw [labeledT0TopologyCount_def, labeledT0TopologyCount_def, labeledT0TopologyCount_def,
    ← Nat.card_prod]
  exact Nat.card_le_card_of_injective wSumLabeledT0 (wSumLabeledT0_injective n m)

/-- Maximum-product lower bound
$\max_{1 \le i \le n + m - 1} T_0(i) T_0(m + n - i) \le T_0(n + m)$ for labeled $T_0$ topologies
when `2 ≤ n + m`. -/
theorem max_labeledT0TopologyCount_mul_le {n m : ℕ} (h : 2 ≤ n + m) :
    (Finset.Icc 1 (n + m - 1)).sup' (Finset.nonempty_Icc.mpr (by omega))
      (fun i ↦ labeledT0TopologyCount i * labeledT0TopologyCount (m + n - i)) ≤
        labeledT0TopologyCount (n + m) :=
  sup_icc_mul_le labeledT0TopologyCount_mul_le h

end Inequalities

end Papers.arxiv_2511_17263
