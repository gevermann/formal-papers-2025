module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kariane Calta, Sarah Covey, Timothy E.
   Goldberg, Lauren L. Rose, Daniel Rose-Levine, "Affine Equivalence of Subsets of
   $\mathbb{F}_2^n$ via Venn Diagrams and Applications to Sidon Sets", arXiv:2509.00556 (v1),
   https://arxiv.org/abs/2509.00556. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00556.ZeroSumSubspace

/-!
# Caps with Size-Dimension Difference 3

Classification and enumeration of subsets and quad caps $S \subseteq \mathbb{F}_2^n$ with
$|S| - \dim(S) = 3$, where $E(S)$ and $\mathrm{Venn}(S, E(S))$ have $\mathbb{F}_2$-dimension $2$.
Because every origin-fixing permutation of $\mathbb{F}_2^2$ is $\mathbb{F}_2$-linear, subsets
$S, T \subseteq \mathbb{F}_2^n$ of size $k$ and affine dimension $d = k - 3$ are affinely
equivalent iff they share the same Venn cardinality multiset and isolated-point count
(equivalently, the same non-isolated Venn cardinality multiset). Sorted triples $a \le b \le c$
arise from a $k$-cap of dimension $k - 3$ iff $a + b + c \le k$, $a, b, c$ have the same parity,
and $6 \le a + b$, yielding an explicit bijection from affine equivalence classes to valid triples
and exact class counts for $8 \le k \le 27$.

## Main declarations
* `nonIsolatedVennCardMultiset`, `vennCardMultiset_eq_cons_nonIsolatedVennCardMultiset`,
  `card_nonIsolatedVennCardMultiset`, `sum_nonIsolatedVennCardMultiset_add_zero_eq_natCard`,
  `nonIsolatedVennCardMultiset_eq_map_vennCoord`, `nonIsolatedVennCardMultiset_rank_two`,
  `ncard_zero_vennRegion_evenZeroSumSubmodule_eq`.
* `linearEquivOfEquivFixZero`, `linearEquivOfEquivFixZero_apply`,
  `linearEquivOfEquivFixZero_symm_apply`.
* `affinelyEquivalent_iff_vennCardMultiset_and_isolated_of_diff_three`,
  `affinelyEquivalent_iff_vennCardMultiset_and_isolated_of_sub_three`,
  `affinelyEquivalent_iff_nonIsolatedVennCardMultiset_eq_of_diff_three`,
  `isQuadCap_iff_six_le_pairwise_sums_of_diff_three`.
* `exists_quadCap_diff_three_in_ambient_iff`,
  `exists_quadCap_diff_three_nonIsolatedVennCardMultiset_iff`.
* `DiffThreeCap`, `diffThreeCapSetoid`, `DiffThreeCapQuotient`, `IsValidDiffThreeTriple`,
  `sortedTripleOfMultiset`, `sortedTripleOfMultiset_spec`, `sortedTripleOfMultiset_eq_of_sorted`,
  `diffThreeCapQuotientEquivTriples`, `isEmpty_diffThreeCap_of_le_eight`,
  `natCard_diffThreeCapQuotient_of_le_eight`, `diffThreeCapClassCount`,
  `natCard_validDiffThreeTriples_eq`, `natCard_diffThreeCapQuotient_eq`,
  `natCard_diffThreeCapQuotient_table`.

## Source correspondence
Section 6 (`\label{sec:diff3}`, lines 1988–2108) of `arXiv:2509.00556v1`:
* `\label{thm:diff-3}`: `linearEquivOfEquivFixZero`,
  `ncard_zero_vennRegion_evenZeroSumSubmodule_eq`,
  `affinelyEquivalent_iff_vennCardMultiset_and_isolated_of_diff_three`,
  `affinelyEquivalent_iff_vennCardMultiset_and_isolated_of_sub_three`,
  `affinelyEquivalent_iff_nonIsolatedVennCardMultiset_eq_of_diff_three`.
* `\label{diff2-cap-lem}`: `isQuadCap_iff_six_le_pairwise_sums_of_diff_three`.
* `\label{thm:size-dim-3}`: `exists_quadCap_diff_three_nonIsolatedVennCardMultiset_iff`,
  `exists_quadCap_diff_three_in_ambient_iff`.
* Table `\label{tab:size-dim-3}`: `DiffThreeCap`, `diffThreeCapSetoid`, `DiffThreeCapQuotient`,
  `IsValidDiffThreeTriple`, `diffThreeCapQuotientEquivTriples`,
  `isEmpty_diffThreeCap_of_le_eight`, `natCard_diffThreeCapQuotient_of_le_eight`,
  `diffThreeCapClassCount`, `natCard_diffThreeCapQuotient_eq`,
  `natCard_diffThreeCapQuotient_table`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2509_00556

open scoped BigOperators symmDiff Affine Papers.arxiv_2509_00556

private lemma zmod_two_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
  rw [← one_smul (ZMod 2) x, ← add_smul, h11, zero_smul]
private lemma zmod_two_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 :=
  match c with | 0 => Or.inl rfl | 1 => Or.inr rfl
private lemma fin_two_vec_cases (v : Fin 2 → ZMod 2) :
    v = 0 ∨ v = ![1, 0] ∨ v = ![0, 1] ∨ v = ![1, 1] := by
  rcases zmod_two_eq_zero_or_one (v 0) with h0 | h0 <;>
    rcases zmod_two_eq_zero_or_one (v 1) with h1 | h1
  · left; ext i; fin_cases i <;> assumption
  · right; right; left; ext i; fin_cases i <;> assumption
  · right; left; ext i; fin_cases i <;> assumption
  · right; right; right; ext i; fin_cases i <;> assumption
private lemma sum_hyperplane_fin_two (f : (Fin 2 → ZMod 2) → ℕ) :
    (∑ u ∈ Finset.univ.filter (fun u ↦ dotProduct u ![1, 0] = 1), f u) = f ![1, 0] + f ![1, 1] ∧
    (∑ u ∈ Finset.univ.filter (fun u ↦ dotProduct u ![0, 1] = 1), f u) = f ![0, 1] + f ![1, 1] ∧
    (∑ u ∈ Finset.univ.filter (fun u ↦ dotProduct u ![1, 1] = 1), f u) = f ![1, 0] + f ![0, 1] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(by decide : Finset.univ.filter (fun u : Fin 2 → ZMod 2 ↦ dotProduct u ![1, 0] = 1) =
      {![1, 0], ![1, 1]})]; exact Finset.sum_pair (by decide)
  · rw [(by decide : Finset.univ.filter (fun u : Fin 2 → ZMod 2 ↦ dotProduct u ![0, 1] = 1) =
      {![0, 1], ![1, 1]})]; exact Finset.sum_pair (by decide)
  · rw [(by decide : Finset.univ.filter (fun u : Fin 2 → ZMod 2 ↦ dotProduct u ![1, 1] = 1) =
      {![1, 0], ![0, 1]})]; exact Finset.sum_pair (by decide)
/-! ### Non-Isolated Venn Cardinality Multiset and Isolated Points -/
/-- The multiset of cardinalities of all nonzero formal Venn regions in `VennRegion V` on a finite
ambient type `α`, excluding the isolated-point region `0 : VennRegion V`. -/
noncomputable def nonIsolatedVennCardMultiset {α : Type*} [Finite α]
    (V : Submodule (ZMod 2) (AsBoolRing (Set α))) : Multiset ℕ :=
  (@Finset.erase (VennRegion V) (Classical.decEq (VennRegion V))
    (@Finset.univ (VennRegion V) (Fintype.ofFinite (VennRegion V))) 0).val.map VennRegion.ncard
/-- Definitional equality for `nonIsolatedVennCardMultiset`. -/
theorem nonIsolatedVennCardMultiset_def {α : Type*} [Finite α]
    (V : Submodule (ZMod 2) (AsBoolRing (Set α))) :
    nonIsolatedVennCardMultiset V =
      (@Finset.erase (VennRegion V) (Classical.decEq (VennRegion V))
        (@Finset.univ (VennRegion V) (Fintype.ofFinite (VennRegion V))) 0).val.map
        VennRegion.ncard := by rfl
private lemma nonIsolatedVennCardMultiset_eq_univ_erase {α : Type*} [Finite α]
    (V : Submodule (ZMod 2) (AsBoolRing (Set α))) [Fintype (VennRegion V)]
    [DecidableEq (VennRegion V)] :
    nonIsolatedVennCardMultiset V =
      ((Finset.univ : Finset (VennRegion V)).erase 0).val.map VennRegion.ncard := by
  rw [nonIsolatedVennCardMultiset_def]
  have hdec : Classical.decEq (VennRegion V) = ‹DecidableEq (VennRegion V)› := Subsingleton.elim _ _
  have hfin : Fintype.ofFinite (VennRegion V) = ‹Fintype (VennRegion V)› := Subsingleton.elim _ _
  rw [hdec, hfin]
/-- The full Venn cardinality multiset `vennCardMultiset V` decomposes into `(0 : VennRegion V)`
followed by `nonIsolatedVennCardMultiset V`. -/
theorem vennCardMultiset_eq_cons_nonIsolatedVennCardMultiset {α : Type*} [Finite α]
    (V : Submodule (ZMod 2) (AsBoolRing (Set α))) :
    vennCardMultiset V = (0 : VennRegion V).ncard ::ₘ nonIsolatedVennCardMultiset V := by
  classical
  cases nonempty_fintype (VennRegion V)
  conv_lhs =>
    rw [vennCardMultiset_eq_univ_map, ← Finset.insert_erase (Finset.mem_univ (0 : VennRegion V))]
  rw [Finset.insert_val_of_notMem (Finset.notMem_erase 0 Finset.univ), Multiset.map_cons,
    nonIsolatedVennCardMultiset_eq_univ_erase]
/-- The number of elements (counting multiplicity) in `nonIsolatedVennCardMultiset V` equals
`2 ^ Module.finrank (ZMod 2) V - 1`. -/
@[simp] theorem card_nonIsolatedVennCardMultiset {α : Type*} [Finite α]
    (V : Submodule (ZMod 2) (AsBoolRing (Set α))) :
    (nonIsolatedVennCardMultiset V).card = 2 ^ Module.finrank (ZMod 2) V - 1 := by
  have hcard := congrArg Multiset.card (vennCardMultiset_eq_cons_nonIsolatedVennCardMultiset V)
  rw [card_vennCardMultiset, Multiset.card_cons] at hcard; omega
/-- Adding `(0 : VennRegion V).ncard` to the sum of `nonIsolatedVennCardMultiset V` recovers
`Nat.card α`. -/
theorem sum_nonIsolatedVennCardMultiset_add_zero_eq_natCard {α : Type*} [Finite α]
    (V : Submodule (ZMod 2) (AsBoolRing (Set α))) :
    (nonIsolatedVennCardMultiset V).sum + (0 : VennRegion V).ncard = Nat.card α := by
  have hsum := congrArg Multiset.sum (vennCardMultiset_eq_cons_nonIsolatedVennCardMultiset V)
  rw [sum_vennCardMultiset, Multiset.sum_cons, add_comm] at hsum; exact hsum.symm
/-- With respect to an ordered basis `b : Module.Basis (Fin r) (ZMod 2) V`,
`nonIsolatedVennCardMultiset V` is obtained by mapping `fun a ↦ (vennCoord b a).ncard` over all
nonzero vectors `a : Fin r → ZMod 2`. -/
theorem nonIsolatedVennCardMultiset_eq_map_vennCoord {α : Type*} [Finite α]
    {V : Submodule (ZMod 2) (AsBoolRing (Set α))} {r : ℕ}
    (b : Module.Basis (Fin r) (ZMod 2) V) :
    nonIsolatedVennCardMultiset V =
      ((Finset.univ : Finset (Fin r → ZMod 2)).erase 0).val.map fun a ↦ (vennCoord b a).ncard := by
  classical
  cases nonempty_fintype (VennRegion V)
  rw [nonIsolatedVennCardMultiset_eq_univ_erase]
  have herase : ((Finset.univ : Finset (VennRegion V)).erase 0) =
      ((Finset.univ : Finset (Fin r → ZMod 2)).erase 0).map (vennCoord b).toEquiv.toEmbedding := by
    ext R
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
      Equiv.toEmbedding_apply, LinearEquiv.coe_toEquiv]
    refine ⟨fun hR ↦ ⟨(vennCoord b).symm R,
      fun h0 ↦ hR (by rw [← (vennCoord b).apply_symm_apply R, h0, map_zero]),
      (vennCoord b).apply_symm_apply R⟩, ?_⟩
    rintro ⟨a, ha, rfl⟩ h0
    exact ha ((vennCoord b).injective (h0.trans (map_zero (vennCoord b)).symm))
  rw [herase, Finset.map_val, Multiset.map_map]; rfl
/-- For any rank-2 ordered basis `b : Module.Basis (Fin 2) (ZMod 2) V`,
`nonIsolatedVennCardMultiset V` is the 3-element multiset of cardinalities at `![1, 0]`, `![0, 1]`,
and `![1, 1]`. -/
theorem nonIsolatedVennCardMultiset_rank_two {α : Type*} [Finite α]
    {V : Submodule (ZMod 2) (AsBoolRing (Set α))}
    (b : Module.Basis (Fin 2) (ZMod 2) V) :
    nonIsolatedVennCardMultiset V =
      ([(vennCoord b ![1, 0]).ncard, (vennCoord b ![0, 1]).ncard,
        (vennCoord b ![1, 1]).ncard] : Multiset ℕ) := by
  rw [nonIsolatedVennCardMultiset_eq_map_vennCoord b, (by decide :
    ((Finset.univ : Finset (Fin 2 → ZMod 2)).erase 0).val =
      (([![1, 0], ![0, 1], ![1, 1]] : List (Fin 2 → ZMod 2)) : Multiset (Fin 2 → ZMod 2)))]; rfl
/-- For any subset `S ⊆ V` of a `ZMod 2`-module, the zero formal Venn region of
`evenZeroSumSubmodule S` has cardinality equal to
`(S ∩ isolatedPoints (evenZeroSumSets S)).ncard`. -/
theorem ncard_zero_vennRegion_evenZeroSumSubmodule_eq {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] (S : Set V) :
    (0 : VennRegion (evenZeroSumSubmodule S)).ncard =
      (S ∩ isolatedPoints (evenZeroSumSets S)).ncard := by
  rw [VennRegion.ncard_def, VennRegion.carrier_zero,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1; ext v
  simp only [Set.mem_image, mem_isolatedPoints, Set.mem_inter_iff]
  rw [← image_ofBoolRing_evenZeroSumSubmodule S]
  refine ⟨fun ⟨⟨v, hvS⟩, hx, hvv⟩ ↦ ?_, fun ⟨hvS, hv⟩ ↦
    ⟨⟨v, hvS⟩, fun A hA hxA ↦ hv (Subtype.val '' A) ⟨A, hA, rfl⟩ ⟨⟨v, hvS⟩, hxA, rfl⟩, rfl⟩⟩
  subst hvv; refine ⟨hvS, ?_⟩
  rintro _ ⟨A, hA, rfl⟩ ⟨y, hyA, hyv⟩
  exact hx A hA (Subtype.ext hyv ▸ hyA)
/-! ### Linearity of Origin-Fixing Permutations of $\mathbb{F}_2^2$ -/
private lemma sum_univ_fin_two_zmod_two : ∑ x : Fin 2 → ZMod 2, x = 0 := by
  ext i; fin_cases i <;> decide
/-- Every permutation `f` of `Fin 2 → ZMod 2` satisfying `f 0 = 0` is an $\mathbb{F}_2$-linear
automorphism. -/
def linearEquivOfEquivFixZero (f : (Fin 2 → ZMod 2) ≃ (Fin 2 → ZMod 2)) (hf0 : f 0 = 0) :
    (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun := f
  invFun := f.symm
  left_inv := f.left_inv
  right_inv := f.right_inv
  map_add' x y := by
    by_cases hx : x = 0; · subst hx; rw [zero_add, hf0, zero_add]
    by_cases hy : y = 0; · subst hy; rw [add_zero, hf0, add_zero]
    by_cases hxy : x = y; · subst hxy; rw [zmod_two_add_self, hf0, zmod_two_add_self]
    have hx_xy : x ≠ x + y := fun h ↦ hy (add_left_cancel (h.symm.trans (add_zero x).symm))
    have hy_xy : y ≠ x + y := fun h ↦ hx (add_right_cancel (h.symm.trans (zero_add y).symm))
    have h0_xy : (0 : Fin 2 → ZMod 2) ≠ x + y := fun h ↦ hxy <| by
      calc x = x + (y + y) := by rw [zmod_two_add_self, add_zero]
        _ = (x + y) + y := by abel
        _ = y := by rw [← h, zero_add]
    let s : Finset (Fin 2 → ZMod 2) := {0, x, y, x + y}
    have hs_card : s.card = 4 := Finset.card_eq_four.mpr
      ⟨0, x, y, x + y, Ne.symm hx, Ne.symm hy, h0_xy, hxy, hx_xy, hy_xy, rfl⟩
    have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s
      (hs_card.trans (by decide : 4 = Fintype.card (Fin 2 → ZMod 2)))
    have hsum_f : ∑ z ∈ s, f z = 0 := hs_univ ▸ (f.sum_comp id).trans sum_univ_fin_two_zmod_two
    have h0_mem : (0 : Fin 2 → ZMod 2) ∉ ({x, y, x + y} : Finset _) := by
      simp [Ne.symm hx, Ne.symm hy, h0_xy]
    have hx_mem : x ∉ ({y, x + y} : Finset _) := by simp [hxy, hx_xy]
    have hy_mem : y ∉ ({x + y} : Finset _) := by simp [hy_xy]
    simp only [s, Finset.sum_insert h0_mem, Finset.sum_insert hx_mem, Finset.sum_insert hy_mem,
      Finset.sum_singleton, hf0, zero_add] at hsum_f
    calc f (x + y) = (f x + f x) + (f y + f y) + f (x + y) := by
          rw [zmod_two_add_self, zmod_two_add_self, add_zero, zero_add]
      _ = (f x + f y) + (f x + (f y + f (x + y))) := by abel
      _ = f x + f y := by rw [hsum_f, add_zero]
  map_smul' c x := by rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> simp [hf0]
/-- Definitional evaluation of `linearEquivOfEquivFixZero`. -/
@[simp, grind =] theorem linearEquivOfEquivFixZero_apply
    (f : (Fin 2 → ZMod 2) ≃ (Fin 2 → ZMod 2)) (hf0 : f 0 = 0) (x : Fin 2 → ZMod 2) :
    linearEquivOfEquivFixZero f hf0 x = f x := by rfl
/-- Definitional evaluation of the inverse of `linearEquivOfEquivFixZero`. -/
@[simp, grind =] theorem linearEquivOfEquivFixZero_symm_apply
    (f : (Fin 2 → ZMod 2) ≃ (Fin 2 → ZMod 2)) (hf0 : f 0 = 0) (y : Fin 2 → ZMod 2) :
    (linearEquivOfEquivFixZero f hf0).symm y = f.symm y := by rfl
/-! ### Affine Equivalence and Cap Criterion for Size-Dimension Difference 3 -/
private lemma multiset_pair_eq_cases {α : Type*} {x₁ x₂ y₁ y₂ : α}
    (h : ([x₁, x₂] : Multiset α) = ([y₁, y₂] : Multiset α)) :
    (x₁ = y₁ ∧ x₂ = y₂) ∨ (x₁ = y₂ ∧ x₂ = y₁) := by
  have hx₁ : x₁ ∈ ([y₁, y₂] : Multiset α) := h ▸ Multiset.mem_cons_self x₁ [x₂]
  simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx₁
  rcases hx₁ with rfl | rfl
  · exact Or.inl ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right x₁).mp h)⟩
  · exact Or.inr ⟨rfl, Multiset.singleton_inj.mp
      ((Multiset.cons_inj_right x₁).mp (h.trans (Multiset.cons_swap y₁ x₁ 0)))⟩
private lemma multiset_triple_eq_cases {α : Type*} {x₁ x₂ x₃ y₁ y₂ y₃ : α}
    (h : ([x₁, x₂, x₃] : Multiset α) = ([y₁, y₂, y₃] : Multiset α)) :
    (x₁ = y₁ ∧ x₂ = y₂ ∧ x₃ = y₃) ∨ (x₁ = y₁ ∧ x₂ = y₃ ∧ x₃ = y₂) ∨
      (x₁ = y₂ ∧ x₂ = y₁ ∧ x₃ = y₃) ∨ (x₁ = y₂ ∧ x₂ = y₃ ∧ x₃ = y₁) ∨
      (x₁ = y₃ ∧ x₂ = y₁ ∧ x₃ = y₂) ∨ (x₁ = y₃ ∧ x₂ = y₂ ∧ x₃ = y₁) := by
  have hx₁ : x₁ ∈ ([y₁, y₂, y₃] : Multiset α) := h ▸ Multiset.mem_cons_self x₁ [x₂, x₃]
  simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx₁
  rcases hx₁ with rfl | rfl | rfl
  · exact (multiset_pair_eq_cases ((Multiset.cons_inj_right x₁).mp h)).imp
      (fun ⟨rfl, rfl⟩ ↦ ⟨rfl, rfl, rfl⟩) (fun h2 ↦ Or.inl ⟨rfl, h2.1, h2.2⟩)
  · exact Or.inr <| Or.inr <| (multiset_pair_eq_cases
      ((Multiset.cons_inj_right x₁).mp (h.trans (Multiset.cons_swap y₁ x₁ [y₃])))).imp
      (fun ⟨rfl, rfl⟩ ↦ ⟨rfl, rfl, rfl⟩) (fun h2 ↦ Or.inl ⟨rfl, h2.1, h2.2⟩)
  · have hswap : ([y₁, y₂, x₁] : Multiset α) = x₁ ::ₘ ([y₁, y₂] : Multiset α) := by
      change y₁ ::ₘ y₂ ::ₘ x₁ ::ₘ 0 = x₁ ::ₘ y₁ ::ₘ y₂ ::ₘ 0
      rw [Multiset.cons_swap y₂ x₁ 0, Multiset.cons_swap y₁ x₁]
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| (multiset_pair_eq_cases
      ((Multiset.cons_inj_right x₁).mp (h.trans hswap))).imp
      (fun ⟨rfl, rfl⟩ ↦ ⟨rfl, rfl, rfl⟩) (fun ⟨rfl, rfl⟩ ↦ ⟨rfl, rfl, rfl⟩)
private lemma exists_perm_fin_two_of_multiset (P Q : (Fin 2 → ZMod 2) → ℕ) (h0 : Q 0 = P 0)
    (hnon : ([P ![1, 0], P ![0, 1], P ![1, 1]] : Multiset ℕ) =
      ([Q ![1, 0], Q ![0, 1], Q ![1, 1]] : Multiset ℕ)) :
    ∃ e : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2), ∀ a, Q (e a) = P a := by
  let u₁ : Fin 2 → ZMod 2 := ![1, 0]
  let u₂ : Fin 2 → ZMod 2 := ![0, 1]
  let u₃ : Fin 2 → ZMod 2 := ![1, 1]
  have mkEquiv : ∀ (f : (Fin 2 → ZMod 2) ≃ (Fin 2 → ZMod 2)) (hf0 : f 0 = 0),
      Q (f u₁) = P u₁ → Q (f u₂) = P u₂ → Q (f u₃) = P u₃ →
      ∃ e : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2), ∀ a, Q (e a) = P a := by
    intro f hf0 hq1 hq2 hq3
    refine ⟨linearEquivOfEquivFixZero f hf0, fun a ↦ ?_⟩
    rcases fin_two_vec_cases a with rfl | rfl | rfl | rfl <;>
      simp [hf0, h0, hq1, hq2, hq3, u₁, u₂, u₃]
  rcases multiset_triple_eq_cases hnon.symm with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ |
      ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · exact mkEquiv (Equiv.refl _) rfl ha hb hc
  · exact mkEquiv (Equiv.swap u₂ u₃) (by decide) ((congrArg Q (by decide)).trans ha)
      ((congrArg Q (by decide)).trans hc) ((congrArg Q (by decide)).trans hb)
  · exact mkEquiv (Equiv.swap u₁ u₂) (by decide) ((congrArg Q (by decide)).trans hb)
      ((congrArg Q (by decide)).trans ha) ((congrArg Q (by decide)).trans hc)
  · exact mkEquiv ((Equiv.swap u₁ u₃).trans (Equiv.swap u₁ u₂)) (by decide)
      ((congrArg Q (by decide)).trans hc) ((congrArg Q (by decide)).trans ha)
      ((congrArg Q (by decide)).trans hb)
  · exact mkEquiv ((Equiv.swap u₁ u₂).trans (Equiv.swap u₁ u₃)) (by decide)
      ((congrArg Q (by decide)).trans hb) ((congrArg Q (by decide)).trans hc)
      ((congrArg Q (by decide)).trans ha)
  · exact mkEquiv (Equiv.swap u₁ u₃) (by decide) ((congrArg Q (by decide)).trans hc)
      ((congrArg Q (by decide)).trans hb) ((congrArg Q (by decide)).trans ha)
private noncomputable def basisFinTwoOfDiffThree {n k d : ℕ} {S : Set (Fin n → ZMod 2)}
    (hSne : S.Nonempty) (hSk : S.ncard = k) (hSd : affineDim (ZMod 2) S = d) (hd : d + 3 = k) :
    Module.Basis (Fin 2) (ZMod 2) (evenZeroSumSubmodule S) := by
  have hfr : Module.finrank (ZMod 2) (evenZeroSumSubmodule S) = 2 := by
    rw [finrank_evenZeroSumSubmodule S hSne, hSk, hSd]; omega
  let bas := Module.Basis.ofVectorSpace (ZMod 2) (evenZeroSumSubmodule S)
  have hFinIdx : Finite (Module.Basis.ofVectorSpaceIndex (ZMod 2) (evenZeroSumSubmodule S)) :=
    Finite.of_injective bas bas.injective
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod 2) (evenZeroSumSubmodule S)) :=
    Fintype.ofFinite _
  exact bas.reindex (Fintype.equivOfCardEq
    (by rw [← Module.finrank_eq_card_basis bas, hfr, Fintype.card_fin]))

/-- Two subsets `S, T ⊆ Fin n → ZMod 2` of cardinality `k` and affine dimension `d` satisfying
`d + 3 = k` are affinely equivalent if and only if they have the same multiset of Venn region
cardinalities and the same number of isolated points. -/
theorem affinelyEquivalent_iff_vennCardMultiset_and_isolated_of_diff_three
    {n k d : ℕ} {S T : Set (Fin n → ZMod 2)}
    (hSk : S.ncard = k) (hTk : T.ncard = k)
    (hSd : affineDim (ZMod 2) S = d) (hTd : affineDim (ZMod 2) T = d) (hd : d + 3 = k) :
    AffinelyEquivalent (ZMod 2) S T ↔
      vennCardMultiset (evenZeroSumSubmodule S) = vennCardMultiset (evenZeroSumSubmodule T) ∧
        (0 : VennRegion (evenZeroSumSubmodule S)).ncard =
          (0 : VennRegion (evenZeroSumSubmodule T)).ncard := by
  refine ⟨fun h ↦ ⟨h.vennCardMultiset_eq, h.ncard_isolatedPoints_eq⟩, fun ⟨hmult, hiso⟩ ↦ ?_⟩
  let bS := basisFinTwoOfDiffThree (Set.nonempty_of_ncard_ne_zero (by omega)) hSk hSd hd
  let bT := basisFinTwoOfDiffThree (Set.nonempty_of_ncard_ne_zero (by omega)) hTk hTd hd
  rw [affinelyEquivalent_iff_exists_linearEquiv_vennCoord_ncard bS bT]
  rw [vennCardMultiset_eq_cons_nonIsolatedVennCardMultiset,
    vennCardMultiset_eq_cons_nonIsolatedVennCardMultiset, hiso] at hmult
  have hnon := (Multiset.cons_inj_right _).mp hmult
  rw [nonIsolatedVennCardMultiset_rank_two bS, nonIsolatedVennCardMultiset_rank_two bT] at hnon
  exact exists_perm_fin_two_of_multiset (fun a ↦ (vennCoord bS a).ncard)
    (fun a ↦ (vennCoord bT a).ncard) (by rw [map_zero, map_zero, hiso]) hnon
/-- Subtraction-form corollary: for `3 ≤ k` and `d = k - 3`, two subsets `S, T ⊆ Fin n → ZMod 2` of
cardinality `k` and affine dimension `d` are affinely equivalent if and only if they share the same
Venn cardinality multiset and isolated-point count. -/
theorem affinelyEquivalent_iff_vennCardMultiset_and_isolated_of_sub_three
    {n k d : ℕ} {S T : Set (Fin n → ZMod 2)}
    (hSk : S.ncard = k) (hTk : T.ncard = k)
    (hSd : affineDim (ZMod 2) S = d) (hTd : affineDim (ZMod 2) T = d)
    (hk : 3 ≤ k) (hd : d = k - 3) :
    AffinelyEquivalent (ZMod 2) S T ↔
      vennCardMultiset (evenZeroSumSubmodule S) = vennCardMultiset (evenZeroSumSubmodule T) ∧
        (0 : VennRegion (evenZeroSumSubmodule S)).ncard =
          (0 : VennRegion (evenZeroSumSubmodule T)).ncard :=
  affinelyEquivalent_iff_vennCardMultiset_and_isolated_of_diff_three hSk hTk hSd hTd
    (hd ▸ Nat.sub_add_cancel hk)
/-- Two subsets `S, T ⊆ Fin n → ZMod 2` of cardinality `k` and affine dimension `d` satisfying
`d + 3 = k` are affinely equivalent if and only if they have the same multiset of non-isolated Venn
region cardinalities. -/
theorem affinelyEquivalent_iff_nonIsolatedVennCardMultiset_eq_of_diff_three
    {n k d : ℕ} {S T : Set (Fin n → ZMod 2)}
    (hSk : S.ncard = k) (hTk : T.ncard = k)
    (hSd : affineDim (ZMod 2) S = d) (hTd : affineDim (ZMod 2) T = d) (hd : d + 3 = k) :
    AffinelyEquivalent (ZMod 2) S T ↔
      nonIsolatedVennCardMultiset (evenZeroSumSubmodule S) =
        nonIsolatedVennCardMultiset (evenZeroSumSubmodule T) := by
  rw [affinelyEquivalent_iff_vennCardMultiset_and_isolated_of_diff_three hSk hTk hSd hTd hd]
  refine ⟨fun ⟨hmult, hiso⟩ ↦ ?_, fun hnon ↦ ?_⟩
  · rw [vennCardMultiset_eq_cons_nonIsolatedVennCardMultiset,
      vennCardMultiset_eq_cons_nonIsolatedVennCardMultiset, hiso] at hmult
    exact (Multiset.cons_inj_right _).mp hmult
  · have hsumS := sum_nonIsolatedVennCardMultiset_add_zero_eq_natCard (evenZeroSumSubmodule S)
    have hsumT := sum_nonIsolatedVennCardMultiset_add_zero_eq_natCard (evenZeroSumSubmodule T)
    rw [Nat.card_coe_set_eq, hSk] at hsumS; rw [Nat.card_coe_set_eq, hTk, ← hnon] at hsumT
    have hiso : (0 : VennRegion (evenZeroSumSubmodule S)).ncard =
        (0 : VennRegion (evenZeroSumSubmodule T)).ncard :=
      Nat.add_left_cancel (hsumS.trans hsumT.symm)
    refine ⟨?_, hiso⟩
    rw [vennCardMultiset_eq_cons_nonIsolatedVennCardMultiset,
      vennCardMultiset_eq_cons_nonIsolatedVennCardMultiset, hiso, hnon]
/-- Let `S ⊆ Fin n → ZMod 2` have cardinality `k` and affine dimension `d` with `d + 3 = k`, and
let `a ≤ b ≤ c` be the non-isolated Venn region cardinalities of `S`. Then `S` is a quad cap if and
only if `6 ≤ a + b`, `6 ≤ b + c`, and `6 ≤ a + c`. -/
theorem isQuadCap_iff_six_le_pairwise_sums_of_diff_three
    {n k d a b c : ℕ} {S : Set (Fin n → ZMod 2)}
    (hSk : S.ncard = k) (hSd : affineDim (ZMod 2) S = d) (hd : d + 3 = k)
    (hab : a ≤ b) (hbc : b ≤ c)
    (hvenn : nonIsolatedVennCardMultiset (evenZeroSumSubmodule S) = ([a, b, c] : Multiset ℕ)) :
    IsQuadCap S ↔ 6 ≤ a + b ∧ 6 ≤ b + c ∧ 6 ≤ a + c := by
  have hSne : S.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hSk, ← hd]; exact Nat.succ_ne_zero _)
  let bS := basisFinTwoOfDiffThree hSne hSk hSd hd
  obtain ⟨h10, h01, h11⟩ := sum_hyperplane_fin_two (fun u ↦ (vennCoord bS u).ncard)
  rw [isQuadCap_iff_forall_ne_zero_six_le_sum_vennCoord bS]
  rw [nonIsolatedVennCardMultiset_rank_two bS] at hvenn
  refine ⟨fun h6 ↦ ?_, fun ⟨hab6, hbc6, hac6⟩ v hv ↦ ?_⟩
  · have hs1 := h10 ▸ h6 ![1, 0] (by decide)
    have hs2 := h01 ▸ h6 ![0, 1] (by decide)
    have hs3 := h11 ▸ h6 ![1, 1] (by decide)
    have hab6 : 6 ≤ a + b := by
      rcases multiset_triple_eq_cases hvenn with
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
    have hac6 : 6 ≤ a + c := Nat.le_trans hab6 (Nat.add_le_add_left hbc a)
    exact ⟨hab6, Nat.le_trans hac6 (Nat.add_le_add_right hab c), hac6⟩
  · have hsums : 6 ≤ (vennCoord bS ![1, 0]).ncard + (vennCoord bS ![1, 1]).ncard ∧
        6 ≤ (vennCoord bS ![0, 1]).ncard + (vennCoord bS ![1, 1]).ncard ∧
        6 ≤ (vennCoord bS ![1, 0]).ncard + (vennCoord bS ![0, 1]).ncard := by
      rcases multiset_triple_eq_cases hvenn with
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        exact ⟨by omega, by omega, by omega⟩
    rcases fin_two_vec_cases v with rfl | rfl | rfl | rfl
    · exact False.elim (hv rfl)
    · rw [h10]; exact hsums.1
    · rw [h01]; exact hsums.2.1
    · rw [h11]; exact hsums.2.2
/-! ### Existence and Classification of $k$-Caps with Size-Dimension Difference 3 -/
section CapConstruction
private def stdAffineBasisVec {n m : ℕ} (hmn : m ≤ n) (i : Fin (m + 1)) : Fin n → ZMod 2 :=
  if hi : (i : ℕ) < m then Pi.single ⟨i, Nat.lt_of_lt_of_le hi hmn⟩ 1 else 0
private lemma injective_stdAffineBasisVec {n m : ℕ} (hmn : m ≤ n) :
    Function.Injective (stdAffineBasisVec hmn) := by
  intro i₁ i₂ h
  by_cases h₁ : (i₁ : ℕ) < m <;> by_cases h₂ : (i₂ : ℕ) < m
  · by_contra hne
    have hval : (i₁ : ℕ) ≠ (i₂ : ℕ) := fun hv ↦ hne (Fin.ext hv)
    have hj := congr_fun h ⟨i₁, Nat.lt_of_lt_of_le h₁ hmn⟩
    simp [stdAffineBasisVec, h₁, h₂, Fin.ext_iff, Ne.symm hval] at hj
  · have hj := congr_fun h ⟨i₁, Nat.lt_of_lt_of_le h₁ hmn⟩; simp [stdAffineBasisVec, h₁, h₂] at hj
  · have hj := congr_fun h ⟨i₂, Nat.lt_of_lt_of_le h₂ hmn⟩; simp [stdAffineBasisVec, h₁, h₂] at hj
  · exact Fin.ext (by omega)
private lemma affineIndependent_stdAffineBasisVec {n m : ℕ} (hmn : m ≤ n) :
    AffineIndependent (ZMod 2) (stdAffineBasisVec hmn) := by
  rw [affineIndependent_iff_linearIndependent_vsub (ZMod 2) (stdAffineBasisVec hmn) (Fin.last m)]
  let e : Fin m ≃ {x : Fin (m + 1) // x ≠ Fin.last m} :=
    ⟨fun j ↦ ⟨j.castSucc, Fin.castSucc_ne_last j⟩,
      fun x ↦ ⟨x.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ x.1.isLt) (fun h ↦ x.2 (Fin.ext h))⟩,
      fun _ ↦ Fin.ext rfl, fun _ ↦ Subtype.ext (Fin.ext rfl)⟩
  rw [← linearIndependent_equiv e]
  have hcomp : ((fun x : {x : Fin (m + 1) // x ≠ Fin.last m} ↦
      stdAffineBasisVec hmn x -ᵥ stdAffineBasisVec hmn (Fin.last m)) ∘ e) =
      (⇑(Pi.basisFun (ZMod 2) (Fin n)) ∘ Fin.castLE hmn) := by
    ext j r; simp [e, stdAffineBasisVec, Fin.val_castSucc, j.isLt, Fin.castLE, Pi.basisFun_apply]
  rw [hcomp]
  exact (Pi.basisFun (ZMod 2) (Fin n)).linearIndependent.comp
    (Fin.castLE hmn) (Fin.castLE_injective hmn)
private lemma card_filter_fin_interval {N l u : ℕ} (hlu : l ≤ u) (huN : u ≤ N) :
    (Finset.univ.filter (fun i : Fin N ↦ l ≤ (i : ℕ) ∧ (i : ℕ) < u)).card = u - l := by
  let emb : Fin (u - l) ↪ Fin N :=
    ⟨fun r ↦ ⟨l + r, by omega⟩, fun r₁ r₂ h ↦ Fin.ext (by injection h; omega)⟩
  have heq : Finset.univ.filter (fun i : Fin N ↦ l ≤ (i : ℕ) ∧ (i : ℕ) < u) =
      Finset.univ.map emb := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    refine ⟨fun ⟨hli, hiu⟩ ↦ ⟨⟨(i : ℕ) - l, by omega⟩, Fin.ext (Nat.add_sub_of_le hli)⟩, ?_⟩
    rintro ⟨r, rfl⟩; exact ⟨Nat.le_add_right l r, by change l + (r : ℕ) < u; omega⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
private lemma same_parity_of_even_sums {a b c : ℕ} (hab : Even (a + b)) (hbc : Even (b + c)) :
    (Even a ∧ Even b ∧ Even c) ∨ (Odd a ∧ Odd b ∧ Odd c) := by
  obtain ⟨mab, hmab⟩ := hab; obtain ⟨mbc, hmbc⟩ := hbc
  rcases Nat.even_or_odd a with ⟨ra, rfl⟩ | ⟨ra, rfl⟩
  · exact Or.inl ⟨⟨ra, rfl⟩, ⟨mab - ra, by omega⟩, ⟨mbc - (mab - ra), by omega⟩⟩
  · exact Or.inr ⟨⟨ra, rfl⟩, ⟨mab - ra - 1, by omega⟩, ⟨mbc - (mab - ra), by omega⟩⟩
private lemma ncard_vennCoord_two_dep {n m : ℕ} {αVec : Fin (m + 1) → Fin n → ZMod 2}
    (hinj : Function.Injective αVec) {w : Fin 2 → Fin n → ZMod 2} (hw_inj : Function.Injective w)
    (hw_not : ∀ j, w j ∉ Set.range αVec) {S : Set (Fin n → ZMod 2)}
    (hS : S = Set.range αVec ∪ Set.range w) (hBS : IsAffineBasis (ZMod 2) (Set.range αVec) S)
    (e : Fin 2 ≃ ↥(S \ Set.range αVec)) (he : ∀ j, ((e j : ↥(S \ Set.range αVec)) : _) = w j)
    (T : Fin 2 → Finset (Fin (m + 1))) [∀ j, DecidablePred (· ∈ T j)]
    (hsupp : ∀ j, basisOddSupport hBS (e j) = (T j).image αVec) (u : Fin 2 → ZMod 2) :
    (vennCoord (dependentZeroSumFinBasis hBS e) u).ncard =
      (Finset.univ.filter fun i : Fin (m + 1) ↦
        (fun r : Fin 2 ↦ if i ∈ T r then (1 : ZMod 2) else 0) = u).card +
      (Finset.univ.filter fun j : Fin 2 ↦ Pi.single j (1 : ZMod 2) = u).card := by
  classical
  let bS := dependentZeroSumFinBasis hBS e
  let enum : Fin (m + 1) ⊕ Fin 2 → ↥S := fun p ↦ match p with
    | .inl i => ⟨αVec i, hS ▸ Set.mem_union_left _ ⟨i, rfl⟩⟩
    | .inr j => ⟨w j, hS ▸ Set.mem_union_right _ ⟨j, rfl⟩⟩
  have henum_bij : Function.Bijective enum := by
    refine ⟨fun p₁ p₂ hp ↦ ?_, fun ⟨v, hv⟩ ↦ (hS ▸ hv).elim
      (fun ⟨i, hi⟩ ↦ ⟨.inl i, Subtype.ext hi⟩) (fun ⟨j, hj⟩ ↦ ⟨.inr j, Subtype.ext hj⟩)⟩
    rcases p₁ with i₁ | j₁ <;> rcases p₂ with i₂ | j₂
    · exact congrArg Sum.inl (hinj (congrArg Subtype.val hp))
    · exact False.elim (hw_not j₂ ⟨i₁, congrArg Subtype.val hp⟩)
    · exact False.elim (hw_not j₁ ⟨i₂, (congrArg Subtype.val hp).symm⟩)
    · exact congrArg Sum.inr (hw_inj (congrArg Subtype.val hp))
  let eqv := Equiv.ofBijective enum henum_bij
  have hcoord : ∀ p : Fin (m + 1) ⊕ Fin 2,
      (vennCoord bS).symm (vennRegionOf (evenZeroSumSubmodule S) (eqv p)) =
        Sum.elim (fun i r ↦ if i ∈ T r then (1 : ZMod 2) else 0)
          (fun j ↦ Pi.single j 1) p := by
    rintro (i | j)
    · ext r
      have hb := vennCoord_symm_vennRegionOf_basis_apply hBS e (r := 2)
        (hb := (⟨i, rfl⟩ : αVec i ∈ Set.range αVec)) r
      have hmem : αVec i ∈ basisOddSupport hBS (e r) ↔ i ∈ T r := by
        rw [hsupp r, Finset.mem_image]
        exact ⟨fun ⟨k, hk, hki⟩ ↦ hinj hki ▸ hk, fun hi ↦ ⟨i, hi, rfl⟩⟩
      change (vennCoord bS).symm (vennRegionOf (evenZeroSumSubmodule S) ⟨αVec i, _⟩) r = _
      rw [hb]; by_cases hi : i ∈ T r <;> simp [hi, hmem]
    · have hpt : (eqv (.inr j) : ↥S) = ⟨(e j).1, (e j).2.1⟩ := Subtype.ext (he j).symm
      change (vennCoord bS).symm (vennRegionOf (evenZeroSumSubmodule S) (eqv (.inr j))) = _
      rw [hpt, vennCoord_symm_vennRegionOf_dependent]; rfl
  rw [VennRegion.ncard_def, ← Set.ncard_image_of_injective _ eqv.symm.injective]
  have himg : eqv.symm '' (vennCoord bS u).carrier =
      ↑(Finset.univ.filter fun p : Fin (m + 1) ⊕ Fin 2 ↦
        Sum.elim (fun i r ↦ if i ∈ T r then (1 : ZMod 2) else 0)
          (fun j ↦ Pi.single j 1) p = u) := by
    ext p
    simp only [Set.mem_image, VennRegion.mem_carrier_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, ← (vennCoord bS).symm_apply_eq, ← hcoord p]
    exact ⟨fun ⟨x, hx, hxp⟩ ↦ by subst hxp; rwa [eqv.apply_symm_apply],
      fun hp ↦ ⟨eqv p, hp, eqv.symm_apply_apply p⟩⟩
  rw [himg, Set.ncard_coe_finset, Finset.card_filter, Fintype.sum_sum_type,
    ← Finset.card_filter, ← Finset.card_filter]; rfl
private lemma construct_diff_three_cap {n k a b c : ℕ}
    (hkn : k ≤ n + 3) (hab : a ≤ b) (hbc : b ≤ c) (hsum : a + b + c ≤ k)
    (hpar : (Even a ∧ Even b ∧ Even c) ∨ (Odd a ∧ Odd b ∧ Odd c)) (h6 : 6 ≤ a + b) :
    ∃ S : Set (Fin n → ZMod 2), IsQuadCap S ∧ S.ncard = k ∧
      affineDim (ZMod 2) S + 3 = k ∧
      nonIsolatedVennCardMultiset (evenZeroSumSubmodule S) = ([a, b, c] : Multiset ℕ) := by
  classical
  let m : ℕ := k - 3
  have hmn : m ≤ n := by omega
  let αVec := stdAffineBasisVec hmn
  have hinj : Function.Injective αVec := injective_stdAffineBasisVec hmn
  let B : Set (Fin n → ZMod 2) := Set.range αVec
  have hB_ind : AffineIndependent (ZMod 2) ((↑) : B → Fin n → ZMod 2) :=
    (affineIndependent_stdAffineBasisVec hmn).range
  let u₁ : ℕ := b - 1; let u₂ : ℕ := (b - 1) + (c - 1); let u₃ : ℕ := (b - 1) + (c - 1) + a
  let Ix : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ 0 ≤ (i : ℕ) ∧ (i : ℕ) < u₁
  let Iy : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ u₁ ≤ (i : ℕ) ∧ (i : ℕ) < u₂
  let Iz : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ u₂ ≤ (i : ℕ) ∧ (i : ℕ) < u₃
  have hcard_Ix : Ix.card = b - 1 :=
    card_filter_fin_interval (N := m + 1) (Nat.zero_le u₁) (by omega)
  have hcard_Iy : Iy.card = c - 1 := by
    simpa [Iy, u₁, u₂] using card_filter_fin_interval (N := m + 1) (l := u₁) (u := u₂)
      (by omega) (by omega)
  have hcard_Iz : Iz.card = a := by
    simpa [Iz, u₂, u₃] using card_filter_fin_interval (N := m + 1) (l := u₂) (u := u₃)
      (by omega) (by omega)
  have hdisj_xz : Disjoint Ix Iz := Finset.disjoint_left.mpr fun i hix hiz ↦ by
    simp only [Ix, Iz, Finset.mem_filter, Finset.mem_univ, true_and] at hix hiz; omega
  have hdisj_yz : Disjoint Iy Iz := Finset.disjoint_left.mpr fun i hiy hiz ↦ by
    simp only [Iy, Iz, Finset.mem_filter, Finset.mem_univ, true_and] at hiy hiz; omega
  let T : Fin 2 → Finset (Fin (m + 1)) := ![Ix ∪ Iz, Iy ∪ Iz]
  have hcard_T0 : (T 0).card = a + b - 1 := by
    change (Ix ∪ Iz).card = a + b - 1
    rw [Finset.card_union_of_disjoint hdisj_xz, hcard_Ix, hcard_Iz]; omega
  have hcard_T1 : (T 1).card = a + c - 1 := by
    change (Iy ∪ Iz).card = a + c - 1
    rw [Finset.card_union_of_disjoint hdisj_yz, hcard_Iy, hcard_Iz]; omega
  have hodd_T : ∀ j : Fin 2, Odd (T j).card := fun j ↦ by
    fin_cases j
    · rw [Fin.zero_eta, hcard_T0]; exact ⟨(a + b - 1) / 2, by
        rcases hpar with ⟨⟨ra, rfl⟩, ⟨rb, rfl⟩, _⟩ | ⟨⟨ra, rfl⟩, ⟨rb, rfl⟩, _⟩ <;> omega⟩
    · rw [Fin.mk_one, hcard_T1]; exact ⟨(a + c - 1) / 2, by
        rcases hpar with ⟨⟨ra, rfl⟩, _, ⟨rc, rfl⟩⟩ | ⟨⟨ra, rfl⟩, _, ⟨rc, rfl⟩⟩ <;> omega⟩
  let F : Fin 2 → Finset (Fin n → ZMod 2) := fun j ↦ (T j).image αVec
  have hF_sub : ∀ j, (↑(F j) : Set (Fin n → ZMod 2)) ⊆ B := fun j ↦ by
    rw [Finset.coe_image]; exact Set.image_subset_range _ _
  have hodd_F : ∀ j, Odd (F j).card := fun j ↦
    (Finset.card_image_of_injective (T j) hinj).symm ▸ hodd_T j
  let w : Fin 2 → Fin n → ZMod 2 := fun j ↦ ∑ v ∈ F j, v
  have hw_not : ∀ j, w j ∉ B := fun j hwB ↦ by
    have hsub1 : (↑({w j} : Finset (Fin n → ZMod 2)) : Set _) ⊆ B :=
      Finset.coe_singleton (w j) ▸ Set.singleton_subset_iff.mpr hwB
    have heq := affineIndependent_eq_of_odd_sum_eq hB_ind (hF_sub j) hsub1 (hodd_F j) odd_one
      (Finset.sum_singleton _ _).symm
    have hc1 : (T j).card = 1 := (Finset.card_image_of_injective (T j) hinj).symm.trans
      ((congrArg Finset.card heq).trans (Finset.card_singleton _))
    fin_cases j <;> [rw [Fin.zero_eta, hcard_T0] at hc1; rw [Fin.mk_one, hcard_T1] at hc1] <;> omega
  have hw01_ne : w 0 ≠ w 1 := fun hw ↦ by
    have heqF := affineIndependent_eq_of_odd_sum_eq hB_ind (hF_sub 0) (hF_sub 1)
      (hodd_F 0) (hodd_F 1) hw
    have i0_F0 : αVec 0 ∈ F 0 := Finset.mem_image_of_mem αVec <| Finset.mem_union_left _ <|
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, by dsimp [u₁]; omega⟩
    obtain ⟨j, hjT1, hj0⟩ := Finset.mem_image.mp (heqF ▸ i0_F0)
    have hj_eq : j = 0 := hinj hj0; subst hj_eq
    simp only [T, Iy, Iz, Matrix.cons_val_one, Matrix.cons_val_zero, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero] at hjT1; omega
  have hw_inj : Function.Injective w := fun j₁ j₂ hj ↦ by
    fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | exact False.elim (hw01_ne hj) |
      exact False.elim (hw01_ne hj.symm)
  let S : Set (Fin n → ZMod 2) := B ∪ Set.range w
  have hBS : IsAffineBasis (ZMod 2) B S := by
    refine ⟨Set.subset_union_left, hB_ind,
      le_antisymm (affineSpan_mono (ZMod 2) Set.subset_union_left) (affineSpan_le.mpr ?_)⟩
    rintro x (hxB | ⟨j, rfl⟩)
    · exact mem_affineSpan (ZMod 2) hxB
    · exact mem_affineSpan_zmod_two_iff.mpr ⟨F j, hF_sub j, hodd_F j, rfl⟩
  have hdisj_BW : Disjoint B (Set.range w) := Set.disjoint_left.mpr fun _ hxB ⟨j, hj⟩ ↦
    hw_not j (hj ▸ hxB)
  have hB_ncard : B.ncard = m + 1 := by rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
  have hS_ncard : S.ncard = k := by
    rw [Set.ncard_union_eq hdisj_BW B.toFinite (Set.range w).toFinite, hB_ncard,
      Set.ncard_range_of_injective hw_inj, Nat.card_fin]; omega
  have hS_dim : affineDim (ZMod 2) S + 3 = k := by
    have hbdim := hBS.ncard_eq_affineDim_zmod_two_add_one ⟨w 0, Set.mem_union_right _ ⟨0, rfl⟩⟩
    rw [hB_ncard] at hbdim; omega
  let depFn : Fin 2 → ↥(S \ B) := fun j ↦ ⟨w j, Set.mem_union_right _ ⟨j, rfl⟩, hw_not j⟩
  have hdep_bij : Function.Bijective depFn :=
    ⟨fun _ _ hj ↦ hw_inj (congrArg Subtype.val hj),
      fun ⟨_, hxS, hxB⟩ ↦ let ⟨j, hj⟩ := hxS.resolve_left hxB; ⟨j, Subtype.ext hj⟩⟩
  let e : Fin 2 ≃ ↥(S \ B) := Equiv.ofBijective depFn hdep_bij
  have he : ∀ j, ((e j : ↥(S \ B)) : Fin n → ZMod 2) = w j := fun _ ↦ rfl
  have hsupp : ∀ j, basisOddSupport hBS (e j) = F j := fun j ↦
    basisOddSupport_eq_of_odd_sum hBS (e j) (hF_sub j) (hodd_F j) (he j).symm
  let bS := dependentZeroSumFinBasis hBS e
  have hnc := ncard_vennCoord_two_dep hinj hw_inj hw_not rfl hBS e he T hsupp
  have hfilt : ∀ (u : Fin 2 → ZMod 2) (I : Finset (Fin (m + 1))),
      (∀ i, (i ∈ T 0 ↔ u 0 = 1) ∧ (i ∈ T 1 ↔ u 1 = 1) ↔ i ∈ I) →
      (Finset.univ.filter fun i : Fin (m + 1) ↦
        (fun r : Fin 2 ↦ if i ∈ T r then (1 : ZMod 2) else 0) = u) = I := fun u I hI ↦ by
    ext i; rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), ← hI i, funext_iff,
      Fin.forall_fin_two]
    exact and_congr (by rcases zmod_two_eq_zero_or_one (u 0) with h | h <;> simp [h])
      (by rcases zmod_two_eq_zero_or_one (u 1) with h | h <;> simp [h])
  have hfilt_Ix := hfilt ![1, 0] Ix fun i ↦ by
    simp only [T, Ix, Iy, Iz, u₁, u₂, u₃, Matrix.cons_val_zero, Matrix.cons_val_one, zero_ne_one,
      iff_true, iff_false, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hfilt_Iy := hfilt ![0, 1] Iy fun i ↦ by
    simp only [T, Ix, Iy, Iz, u₁, u₂, u₃, Matrix.cons_val_zero, Matrix.cons_val_one, zero_ne_one,
      iff_true, iff_false, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hfilt_Iz := hfilt ![1, 1] Iz fun i ↦ by
    simp only [T, Ix, Iy, Iz, u₁, u₂, u₃, Matrix.cons_val_zero, Matrix.cons_val_one, iff_true,
      Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hncard_10 : (vennCoord bS ![1, 0]).ncard = b := by
    rw [hnc ![1, 0], hfilt_Ix, hcard_Ix, (by decide : (Finset.univ.filter fun j : Fin 2 ↦
      Pi.single j (1 : ZMod 2) = ![1, 0]).card = 1)]; omega
  have hncard_01 : (vennCoord bS ![0, 1]).ncard = c := by
    rw [hnc ![0, 1], hfilt_Iy, hcard_Iy, (by decide : (Finset.univ.filter fun j : Fin 2 ↦
      Pi.single j (1 : ZMod 2) = ![0, 1]).card = 1)]; omega
  have hncard_11 : (vennCoord bS ![1, 1]).ncard = a := by
    rw [hnc ![1, 1], hfilt_Iz, hcard_Iz, (by decide : (Finset.univ.filter fun j : Fin 2 ↦
      Pi.single j (1 : ZMod 2) = ![1, 1]).card = 0), add_zero]
  have hvenn :
      nonIsolatedVennCardMultiset (evenZeroSumSubmodule S) = ([a, b, c] : Multiset ℕ) := by
    rw [nonIsolatedVennCardMultiset_rank_two bS, hncard_10, hncard_01, hncard_11]
    change b ::ₘ c ::ₘ a ::ₘ 0 = a ::ₘ b ::ₘ c ::ₘ 0
    rw [Multiset.cons_swap c a 0, Multiset.cons_swap b a]
  have hac6 : 6 ≤ a + c := Nat.le_trans h6 (Nat.add_le_add_left hbc a)
  have hCap : IsQuadCap S :=
    (isQuadCap_iff_six_le_pairwise_sums_of_diff_three hS_ncard rfl hS_dim hab hbc hvenn).mpr
      ⟨h6, Nat.le_trans hac6 (Nat.add_le_add_right hab c), hac6⟩
  exact ⟨S, hCap, hS_ncard, hS_dim, hvenn⟩
end CapConstruction

/-- Fixed-ambient-dimension classification: for positive `k` with `k ≤ n + 3` and `a ≤ b ≤ c`,
there exists a quad cap `S ⊆ Fin n → ZMod 2` of size `k`, affine dimension `k - 3`, and
non-isolated Venn cardinality multiset `[a, b, c]` if and only if `a + b + c ≤ k`, `a, b, c` all
have the same parity, and `6 ≤ a + b`. -/
theorem exists_quadCap_diff_three_in_ambient_iff {n k a b c : ℕ}
    (hk : 0 < k) (hkn : k ≤ n + 3) (hab : a ≤ b) (hbc : b ≤ c) :
    (∃ S : Set (Fin n → ZMod 2), IsQuadCap S ∧ S.ncard = k ∧
      affineDim (ZMod 2) S + 3 = k ∧
      nonIsolatedVennCardMultiset (evenZeroSumSubmodule S) = ([a, b, c] : Multiset ℕ)) ↔
      a + b + c ≤ k ∧ ((Even a ∧ Even b ∧ Even c) ∨ (Odd a ∧ Odd b ∧ Odd c)) ∧ 6 ≤ a + b := by
  refine ⟨?_, fun ⟨hsum, hpar, h6⟩ ↦ construct_diff_three_cap hkn hab hbc hsum hpar h6⟩
  rintro ⟨S, hCap, hSk, hSd, hvenn⟩
  let bS := basisFinTwoOfDiffThree
    (Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_eq hk hSk.symm))) hSk rfl hSd
  have hsum_eq := sum_nonIsolatedVennCardMultiset_add_zero_eq_natCard (evenZeroSumSubmodule S)
  rw [hvenn, Nat.card_coe_set_eq, hSk] at hsum_eq
  simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero] at hsum_eq
  obtain ⟨h10, h01, h11⟩ := sum_hyperplane_fin_two (fun u ↦ (vennCoord bS u).ncard)
  obtain ⟨m10, hm10⟩ := h10 ▸ even_sum_vennCoord_ncard_of_dotProduct_eq_one bS ![1, 0]
  obtain ⟨m01, hm01⟩ := h01 ▸ even_sum_vennCoord_ncard_of_dotProduct_eq_one bS ![0, 1]
  obtain ⟨m11, hm11⟩ := h11 ▸ even_sum_vennCoord_ncard_of_dotProduct_eq_one bS ![1, 1]
  have hvenn' := (nonIsolatedVennCardMultiset_rank_two bS).symm.trans hvenn
  have hpar : (Even a ∧ Even b ∧ Even c) ∨ (Odd a ∧ Odd b ∧ Odd c) := by
    have hev : Even (a + b) ∧ Even (b + c) := by
      rcases multiset_triple_eq_cases hvenn' with
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨⟨m11, hm11⟩, ⟨m01, hm01⟩⟩
      · exact ⟨⟨m10, hm10⟩, ⟨m01, by omega⟩⟩
      · exact ⟨⟨m11, by omega⟩, ⟨m10, hm10⟩⟩
      · exact ⟨⟨m10, by omega⟩, ⟨m11, hm11⟩⟩
      · exact ⟨⟨m01, hm01⟩, ⟨m10, by omega⟩⟩
      · exact ⟨⟨m01, by omega⟩, ⟨m11, by omega⟩⟩
    exact same_parity_of_even_sums hev.1 hev.2
  have h6 : 6 ≤ a + b :=
    ((isQuadCap_iff_six_le_pairwise_sums_of_diff_three hSk rfl hSd hab hbc hvenn).mp hCap).1
  exact ⟨by omega, hpar, h6⟩
/-- Existential-ambient classification: for positive `k` and `a ≤ b ≤ c`, there exist `n : ℕ` and
a quad cap `S ⊆ Fin n → ZMod 2` of size `k` with `affineDim (ZMod 2) S + 3 = k` and non-isolated
Venn cardinality multiset `[a, b, c]` if and only if `a + b + c ≤ k`, `a, b, c` all have the same
parity, and `6 ≤ a + b`. -/
theorem exists_quadCap_diff_three_nonIsolatedVennCardMultiset_iff {k a b c : ℕ}
    (hk : 0 < k) (hab : a ≤ b) (hbc : b ≤ c) :
    (∃ (n : ℕ) (S : Set (Fin n → ZMod 2)), IsQuadCap S ∧ S.ncard = k ∧
      affineDim (ZMod 2) S + 3 = k ∧
      nonIsolatedVennCardMultiset (evenZeroSumSubmodule S) = ([a, b, c] : Multiset ℕ)) ↔
      a + b + c ≤ k ∧ ((Even a ∧ Even b ∧ Even c) ∨ (Odd a ∧ Odd b ∧ Odd c)) ∧ 6 ≤ a + b := by
  refine ⟨fun ⟨n, S, hCap, hSk, hSd, hvenn⟩ ↦ ?_, fun hrhs ↦ ?_⟩
  · have hkn : k ≤ n + 3 := by have := affineDim_zmod_two_le S; omega
    exact (exists_quadCap_diff_three_in_ambient_iff hk hkn hab hbc).mp ⟨S, hCap, hSk, hSd, hvenn⟩
  · exact ⟨k,
      (exists_quadCap_diff_three_in_ambient_iff hk (Nat.le_add_right k 3) hab hbc).mpr hrhs⟩

/-! ### Equivalence Classes of Size-Dimension Difference 3 Caps and Enumeration -/

/-- The type of quad caps `S ⊆ Fin n → ZMod 2` of cardinality `k` with
`affineDim (ZMod 2) S + 3 = k`. -/
@[expose] def DiffThreeCap (n k : ℕ) : Type :=
  {S : Set (Fin n → ZMod 2) // IsQuadCap S ∧ S.ncard = k ∧ affineDim (ZMod 2) S + 3 = k}
/-- Finiteness of `DiffThreeCap n k` in the finite ambient space `Fin n → ZMod 2`. -/
instance instFiniteDiffThreeCap (n k : ℕ) : Finite (DiffThreeCap n k) := Subtype.finite
/-- The setoid on `DiffThreeCap n k` identifying affinely equivalent caps over `ZMod 2`. -/
def diffThreeCapSetoid (n k : ℕ) : Setoid (DiffThreeCap n k) where
  r C₁ C₂ := AffinelyEquivalent (ZMod 2) C₁.1 C₂.1
  iseqv := ⟨fun C ↦ AffinelyEquivalent.refl (ZMod 2) C.1, fun h ↦ h.symm,
    fun h₁ h₂ ↦ h₁.trans h₂⟩
/-- Two elements of `DiffThreeCap n k` are related by `diffThreeCapSetoid n k` iff their underlying
subsets are affinely equivalent over `ZMod 2`. -/
@[simp, grind =] theorem diffThreeCapSetoid_rel {n k : ℕ} (C₁ C₂ : DiffThreeCap n k) :
    (diffThreeCapSetoid n k).r C₁ C₂ ↔ AffinelyEquivalent (ZMod 2) C₁.1 C₂.1 := by rfl
/-- The quotient type of affine equivalence classes of `k`-caps in `Fin n → ZMod 2` with
size-dimension difference `3`. -/
def DiffThreeCapQuotient (n k : ℕ) : Type := Quotient (diffThreeCapSetoid n k)
/-- Finiteness of `DiffThreeCapQuotient n k`. -/
instance instFiniteDiffThreeCapQuotient (n k : ℕ) : Finite (DiffThreeCapQuotient n k) :=
  Quotient.finite (diffThreeCapSetoid n k)
/-- Validity predicate on sorted triples `t = (a, b, c) : ℕ × ℕ × ℕ` characterizing the
non-isolated Venn region cardinalities of `k`-caps with size-dimension difference `3`. -/
def IsValidDiffThreeTriple (k : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 ≤ k ∧
    ((Even t.1 ∧ Even t.2.1 ∧ Even t.2.2) ∨ (Odd t.1 ∧ Odd t.2.1 ∧ Odd t.2.2)) ∧ 6 ≤ t.1 + t.2.1
/-- Definitional equality for `IsValidDiffThreeTriple`. -/
theorem isValidDiffThreeTriple_def (k : ℕ) (t : ℕ × ℕ × ℕ) : IsValidDiffThreeTriple k t =
    (t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 ≤ k ∧
      ((Even t.1 ∧ Even t.2.1 ∧ Even t.2.2) ∨ (Odd t.1 ∧ Odd t.2.1 ∧ Odd t.2.2)) ∧
      6 ≤ t.1 + t.2.1) := by rfl
/-- Unfolding characterization for `IsValidDiffThreeTriple`. -/
@[simp, grind =] theorem isValidDiffThreeTriple_iff {k : ℕ} {t : ℕ × ℕ × ℕ} :
    IsValidDiffThreeTriple k t ↔
      t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 ≤ k ∧
        ((Even t.1 ∧ Even t.2.1 ∧ Even t.2.2) ∨ (Odd t.1 ∧ Odd t.2.1 ∧ Odd t.2.2)) ∧
        6 ≤ t.1 + t.2.1 := by rfl
/-- Extracts the sorted triple `(a, b, c)` from a 3-element `Multiset ℕ` via `Multiset.sort`
(defaulting to `(0, 0, 0)` on multisets of cardinality other than `3`). -/
def sortedTripleOfMultiset (M : Multiset ℕ) : ℕ × ℕ × ℕ :=
  match M.sort (· ≤ ·) with
  | [a, b, c] => (a, b, c)
  | _ => (0, 0, 0)
/-- On any 3-element `Multiset ℕ`, `sortedTripleOfMultiset M` produces a sorted triple whose
elements reconstruct `M`. -/
theorem sortedTripleOfMultiset_spec {M : Multiset ℕ} (hM : M.card = 3) :
    let t := sortedTripleOfMultiset M
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ M = ([t.1, t.2.1, t.2.2] : Multiset ℕ) := by
  have hL : (M.sort (· ≤ ·)).length = 3 := (Multiset.length_sort (· ≤ ·)).trans hM
  have hp : (M.sort (· ≤ ·)).Pairwise (· ≤ ·) := M.pairwise_sort (· ≤ ·)
  have hsort : ((M.sort (· ≤ ·) : List ℕ) : Multiset ℕ) = M := M.sort_eq (· ≤ ·)
  dsimp only [sortedTripleOfMultiset]
  rcases hLM : M.sort (· ≤ ·) with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> rw [hLM] at hL hp hsort <;>
    simp at hL
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hp
  exact ⟨hp.1.1, hp.2.1, hsort.symm⟩
/-- Uniqueness of `sortedTripleOfMultiset`: if `a ≤ b ≤ c` and `M = [a, b, c]`, then
`sortedTripleOfMultiset M = (a, b, c)`. -/
theorem sortedTripleOfMultiset_eq_of_sorted {M : Multiset ℕ} {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (heq : M = ([a, b, c] : Multiset ℕ)) :
    sortedTripleOfMultiset M = (a, b, c) := by
  have hsort : M.sort (· ≤ ·) = [a, b, c] := by
    rw [heq, Multiset.coe_sort]
    exact List.mergeSort_eq_self _ (by simp [hab, hbc, Nat.le_trans hab hbc])
  simp [sortedTripleOfMultiset, hsort]
/-- Explicit bijection between affine equivalence classes of `k`-caps in `Fin n → ZMod 2` of affine
dimension `k - 3` and valid sorted triples `(a, b, c)` of non-isolated Venn region cardinalities
whenever `0 < k` and `k ≤ n + 3`. -/
noncomputable def diffThreeCapQuotientEquivTriples {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n + 3) :
    DiffThreeCapQuotient n k ≃ {t : ℕ × ℕ × ℕ // IsValidDiffThreeTriple k t} := by
  have card3 : ∀ C : DiffThreeCap n k,
      (nonIsolatedVennCardMultiset (evenZeroSumSubmodule C.1)).card = 3 := fun C ↦ by
    have hSne : C.1.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_eq hk C.2.2.1.symm))
    rw [card_nonIsolatedVennCardMultiset, finrank_evenZeroSumSubmodule C.1 hSne, C.2.2.1]
    have hdim := C.2.2.2; have hfr : k - (affineDim (ZMod 2) C.1 + 1) = 2 := by omega
    rw [hfr]; rfl
  have validOfCap : ∀ C : DiffThreeCap n k, IsValidDiffThreeTriple k
      (sortedTripleOfMultiset (nonIsolatedVennCardMultiset (evenZeroSumSubmodule C.1))) :=
    fun C ↦ by
      have hspec := sortedTripleOfMultiset_spec (card3 C)
      have hvalid := (exists_quadCap_diff_three_in_ambient_iff hk hkn hspec.1 hspec.2.1).mp
        ⟨C.1, C.2.1, C.2.2.1, C.2.2.2, hspec.2.2⟩
      exact ⟨hspec.1, hspec.2.1, hvalid.1, hvalid.2.1, hvalid.2.2⟩
  let capToTriple : DiffThreeCap n k → {t : ℕ × ℕ × ℕ // IsValidDiffThreeTriple k t} := fun C ↦
    ⟨sortedTripleOfMultiset (nonIsolatedVennCardMultiset (evenZeroSumSubmodule C.1)), validOfCap C⟩
  have capToTriple_congr : ∀ C₁ C₂ : DiffThreeCap n k, (diffThreeCapSetoid n k).r C₁ C₂ →
      capToTriple C₁ = capToTriple C₂ := fun C₁ C₂ hrel ↦ Subtype.ext <| congrArg
    sortedTripleOfMultiset ((affinelyEquivalent_iff_nonIsolatedVennCardMultiset_eq_of_diff_three
      C₁.2.2.1 C₂.2.2.1 rfl hrel.symm.affineDim_eq C₁.2.2.2).mp hrel)
  have tripleExists : ∀ t : {t : ℕ × ℕ × ℕ // IsValidDiffThreeTriple k t},
      ∃ S : Set (Fin n → ZMod 2), IsQuadCap S ∧ S.ncard = k ∧ affineDim (ZMod 2) S + 3 = k ∧
        nonIsolatedVennCardMultiset (evenZeroSumSubmodule S) =
          ([t.1.1, t.1.2.1, t.1.2.2] : Multiset ℕ) := fun ⟨_, ht⟩ ↦
    (exists_quadCap_diff_three_in_ambient_iff hk hkn ht.1 ht.2.1).mpr
      ⟨ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2⟩
  refine
    { toFun := Quotient.lift capToTriple capToTriple_congr
      invFun := fun t ↦ let hS := (tripleExists t).choose_spec
        Quotient.mk (diffThreeCapSetoid n k) ⟨(tripleExists t).choose, hS.1, hS.2.1, hS.2.2.1⟩
      left_inv := fun q ↦ ?_
      right_inv := fun ⟨(a, b, c), ht⟩ ↦ Subtype.ext <| sortedTripleOfMultiset_eq_of_sorted
        ht.1 ht.2.1 (tripleExists ⟨(a, b, c), ht⟩).choose_spec.2.2.2 }
  obtain ⟨C, rfl⟩ := Quotient.exists_rep q
  apply Quotient.sound
  let hS := (tripleExists (capToTriple C)).choose_spec
  exact (affinelyEquivalent_iff_nonIsolatedVennCardMultiset_eq_of_diff_three
    hS.2.1 C.2.2.1 rfl (by have := hS.2.2.1; have := C.2.2.2; omega) hS.2.2.1).mpr
    (hS.2.2.2.trans (sortedTripleOfMultiset_spec (card3 C)).2.2.symm)
/-- No quad cap of size `k ≤ 8` in `Fin n → ZMod 2` has affine dimension `k - 3`. -/
theorem isEmpty_diffThreeCap_of_le_eight {n k : ℕ} (hk : k ≤ 8) : IsEmpty (DiffThreeCap n k) := by
  refine ⟨fun C ↦ ?_⟩
  have hk0 : 0 < k := by have := C.2.2.2; omega
  have hkn : k ≤ n + 3 := by have := affineDim_zmod_two_le C.1; have := C.2.2.2; omega
  obtain ⟨hab, hbc, hsum, -, h6⟩ :=
    (diffThreeCapQuotientEquivTriples hk0 hkn (Quotient.mk (diffThreeCapSetoid n k) C)).2
  omega
/-- For `k ≤ 8`, there are `0` affine equivalence classes of `k`-caps with size-dimension
difference `3`. -/
theorem natCard_diffThreeCapQuotient_of_le_eight {n k : ℕ} (hk : k ≤ 8) :
    Nat.card (DiffThreeCapQuotient n k) = 0 := by
  have hempty : IsEmpty (DiffThreeCap n k) := isEmpty_diffThreeCap_of_le_eight hk
  have hq : IsEmpty (DiffThreeCapQuotient n k) := ⟨Quotient.ind fun C ↦ hempty.false C⟩
  exact Nat.card_of_isEmpty
/-- Computable double-range sum counting valid sorted triples `(a, b, c)` for a given cap size `k`,
obtained via the parity parameterization `b = a + 2 * j`, `c = b + 2 * m`. -/
def diffThreeCapClassCount (k : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (k / 3 + 1), ∑ j ∈ Finset.range ((k - 3 * a) / 4 + 1),
    if 3 ≤ a + j then (k - (3 * a + 4 * j)) / 2 + 1 else 0
/-- Definitional equality for `diffThreeCapClassCount`. -/
theorem diffThreeCapClassCount_def (k : ℕ) : diffThreeCapClassCount k =
    ∑ a ∈ Finset.range (k / 3 + 1), ∑ j ∈ Finset.range ((k - 3 * a) / 4 + 1),
      if 3 ≤ a + j then (k - (3 * a + 4 * j)) / 2 + 1 else 0 := by rfl
private def tripleFiber (k a j : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  if 3 ≤ a + j then
    (Finset.range ((k - (3 * a + 4 * j)) / 2 + 1)).map
      ⟨fun m ↦ (a, a + 2 * j, a + 2 * j + 2 * m),
        fun _ _ h ↦ by injection h with _ h₂; injection h₂ with _ h₃; omega⟩
  else ∅
private lemma mem_tripleFiber_coords {k a j : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ tripleFiber k a j) :
    t.1 = a ∧ t.2.1 = a + 2 * j := by
  dsimp only [tripleFiber] at ht; split_ifs at ht
  · rcases Finset.mem_map.mp ht with ⟨m, -, rfl⟩; exact ⟨rfl, rfl⟩
  · simp at ht
private def validDiffThreeFinset (k : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (k / 3 + 1)).biUnion fun a ↦
    (Finset.range ((k - 3 * a) / 4 + 1)).biUnion fun j ↦ tripleFiber k a j
private lemma mem_validDiffThreeFinset_iff {k : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ validDiffThreeFinset k ↔ IsValidDiffThreeTriple k t := by
  rcases t with ⟨a, b, c⟩
  simp only [validDiffThreeFinset, tripleFiber, Finset.mem_biUnion, Finset.mem_range,
    isValidDiffThreeTriple_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a', ha', j, hj, hmem⟩
    split_ifs at hmem with haj
    · rcases Finset.mem_map.mp hmem with ⟨m, hm, heq⟩
      rw [Finset.mem_range] at hm
      injection heq with ha_eq hbc_eq; injection hbc_eq with hb_eq hc_eq; subst ha_eq hb_eq hc_eq
      refine ⟨by omega, by omega, by omega, ?_, by omega⟩
      exact (Nat.even_or_odd a').imp
        (fun ⟨r, hr⟩ ↦ ⟨⟨r, hr⟩, ⟨r + j, by omega⟩, ⟨r + j + m, by omega⟩⟩)
        (fun ⟨r, hr⟩ ↦ ⟨⟨r, hr⟩, ⟨r + j, by omega⟩, ⟨r + j + m, by omega⟩⟩)
    · simp at hmem
  · rintro ⟨hab, hbc, hsum, hpar, h6⟩
    have hdiv : (b - a) % 2 = 0 ∧ (c - b) % 2 = 0 := by
      rcases hpar with ⟨⟨ra, rfl⟩, ⟨rb, rfl⟩, ⟨rc, rfl⟩⟩ | ⟨⟨ra, rfl⟩, ⟨rb, rfl⟩, ⟨rc, rfl⟩⟩ <;>
        exact ⟨by omega, by omega⟩
    let j := (b - a) / 2; let m := (c - b) / 2
    have haj : 3 ≤ a + j := by omega
    refine ⟨a, by omega, j, by omega, ?_⟩
    simp only [haj, ↓reduceIte, Finset.mem_map, Finset.mem_range]
    exact ⟨m, by omega, Prod.ext rfl (Prod.ext (by change a + 2 * ((b - a) / 2) = b; omega)
      (by change a + 2 * ((b - a) / 2) + 2 * ((c - b) / 2) = c; omega))⟩
/-- Finiteness of `{t : ℕ × ℕ × ℕ // IsValidDiffThreeTriple k t}`. -/
scoped instance instFiniteValidDiffThreeTriple (k : ℕ) :
    Finite {t : ℕ × ℕ × ℕ // IsValidDiffThreeTriple k t} :=
  Finite.of_equiv ↥(validDiffThreeFinset k)
    (Equiv.subtypeEquivRight fun _ ↦ mem_validDiffThreeFinset_iff)
private lemma card_validDiffThreeFinset (k : ℕ) :
    (validDiffThreeFinset k).card = diffThreeCapClassCount k := by
  rw [validDiffThreeFinset, diffThreeCapClassCount_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a _ ↦ (Finset.card_biUnion ?_).trans ?_
    · intro j₁ _ j₂ _ hj₁₂
      refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ hj₁₂ ?_
      have h1 := (mem_tripleFiber_coords ht₁).2; have h2 := (mem_tripleFiber_coords ht₂).2; omega
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [tripleFiber]; split_ifs <;> simp
  · intro a₁ _ a₂ _ ha₁₂
    refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ ha₁₂ ?_
    obtain ⟨j₁, -, ht₁⟩ := Finset.mem_biUnion.mp ht₁
    obtain ⟨j₂, -, ht₂⟩ := Finset.mem_biUnion.mp ht₂
    exact (mem_tripleFiber_coords ht₁).1.symm.trans (mem_tripleFiber_coords ht₂).1
/-- The number of valid triples `t` satisfying `IsValidDiffThreeTriple k t` equals
`diffThreeCapClassCount k`. -/
theorem natCard_validDiffThreeTriples_eq (k : ℕ) :
    Nat.card {t : ℕ × ℕ × ℕ // IsValidDiffThreeTriple k t} = diffThreeCapClassCount k := by
  have heq : Nat.card {t : ℕ × ℕ × ℕ // IsValidDiffThreeTriple k t} =
      Nat.card ↥(validDiffThreeFinset k) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_validDiffThreeFinset_iff.symm)
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_coe, card_validDiffThreeFinset]
/-- Whenever `k ≤ n + 3`, the number of affine equivalence classes of `k`-caps in
`Fin n → ZMod 2` of affine dimension `k - 3` equals `diffThreeCapClassCount k`. -/
theorem natCard_diffThreeCapQuotient_eq {n k : ℕ} (hkn : k ≤ n + 3) :
    Nat.card (DiffThreeCapQuotient n k) = diffThreeCapClassCount k := by
  by_cases hk : 0 < k
  · rw [Nat.card_congr (diffThreeCapQuotientEquivTriples hk hkn), natCard_validDiffThreeTriples_eq]
  · obtain rfl : k = 0 := by omega
    exact (natCard_diffThreeCapQuotient_of_le_eight (by omega : 0 ≤ 8)).trans rfl
private lemma natCard_quotient_of_count {k m : ℕ} (heq : diffThreeCapClassCount k = m)
    (n : ℕ) (h : k ≤ n + 3) : Nat.card (DiffThreeCapQuotient n k) = m :=
  (natCard_diffThreeCapQuotient_eq h).trans heq
/-- Exact numbers of affine equivalence classes of `k`-caps in `Fin n → ZMod 2` of affine dimension
`k - 3` for `8 ≤ k ≤ 27` whenever `k ≤ n + 3`:
`0, 1, 2, 4, 7, 10, 14, 19, 25, 31, 39, 47, 57, 67, 79, 91, 106, 120, 137, 154`. -/
theorem natCard_diffThreeCapQuotient_table :
    (∀ n, 8 ≤ n + 3 → Nat.card (DiffThreeCapQuotient n 8) = 0) ∧
    (∀ n, 9 ≤ n + 3 → Nat.card (DiffThreeCapQuotient n 9) = 1) ∧
    (∀ n, 10 ≤ n + 3 → Nat.card (DiffThreeCapQuotient n 10) = 2) ∧
    (∀ n, 11 ≤ n + 3 → Nat.card (DiffThreeCapQuotient n 11) = 4) ∧
    (∀ n, 12 ≤ n + 3 → Nat.card (DiffThreeCapQuotient n 12) = 7) ∧
    (∀ n, 13 ≤ n + 3 → Nat.card (DiffThreeCapQuotient n 13) = 10) ∧
    (∀ n, 14 ≤ n + 3 → Nat.card (DiffThreeCapQuotient n 14) = 14) ∧
    (∀ n, 15 ≤ n + 3 → Nat.card (DiffThreeCapQuotient n 15) = 19) ∧
    (∀ n, 16 ≤ n + 3 → Nat.card (DiffThreeCapQuotient n 16) = 25) ∧
    (∀ n, 17 ≤ n + 3 → Nat.card (DiffThreeCapQuotient n 17) = 31) ∧
    (∀ n, 18 ≤ n + 3 → Nat.card (DiffThreeCapQuotient n 18) = 39) ∧
    (∀ n, 19 ≤ n + 3 → Nat.card (DiffThreeCapQuotient n 19) = 47) ∧
    (∀ n, 20 ≤ n + 3 → Nat.card (DiffThreeCapQuotient n 20) = 57) ∧
    (∀ n, 21 ≤ n + 3 → Nat.card (DiffThreeCapQuotient n 21) = 67) ∧
    (∀ n, 22 ≤ n + 3 → Nat.card (DiffThreeCapQuotient n 22) = 79) ∧
    (∀ n, 23 ≤ n + 3 → Nat.card (DiffThreeCapQuotient n 23) = 91) ∧
    (∀ n, 24 ≤ n + 3 → Nat.card (DiffThreeCapQuotient n 24) = 106) ∧
    (∀ n, 25 ≤ n + 3 → Nat.card (DiffThreeCapQuotient n 25) = 120) ∧
    (∀ n, 26 ≤ n + 3 → Nat.card (DiffThreeCapQuotient n 26) = 137) ∧
    (∀ n, 27 ≤ n + 3 → Nat.card (DiffThreeCapQuotient n 27) = 154) := by
  exact ⟨natCard_quotient_of_count rfl, natCard_quotient_of_count rfl,
    natCard_quotient_of_count rfl, natCard_quotient_of_count rfl,
    natCard_quotient_of_count rfl, natCard_quotient_of_count rfl,
    natCard_quotient_of_count rfl, natCard_quotient_of_count rfl,
    natCard_quotient_of_count rfl, natCard_quotient_of_count rfl,
    natCard_quotient_of_count rfl, natCard_quotient_of_count rfl,
    natCard_quotient_of_count rfl, natCard_quotient_of_count rfl,
    natCard_quotient_of_count rfl, natCard_quotient_of_count rfl,
    natCard_quotient_of_count rfl, natCard_quotient_of_count rfl,
    natCard_quotient_of_count rfl, natCard_quotient_of_count rfl⟩

end Papers.arxiv_2509_00556

end
