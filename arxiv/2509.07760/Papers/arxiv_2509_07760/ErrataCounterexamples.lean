module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisai Xue, "A directed
   Andrásfai-Erdős-Sós theorem and chromatic profiles of oriented cycles", arXiv:2509.07760,
   https://arxiv.org/abs/2509.07760. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07760.Defs
public import Papers.arxiv_2509_07760.DirectedOddCycles
public import Papers.arxiv_2509_07760.PentagonPathIntersection

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Source Discrepancies (`arxiv-2509.07760`)

Concrete, genuine-carrier counterexamples (proved under standard Lean axioms only) witnessing every
source discrepancy documented in `README.md#formalization-notes`:

1. `prop:3.1` (`main.tex:655-657`) at small/even `n`: `aGraph_even_minOutDegree_ne`,
   `aGraph_four_minOutDegree_ne`, `aGraph_two_chromaticNumber_ne`.
2. `prop:3.2` (`main.tex:795-797`) at `n = 2`: `bGraph_two_chromaticNumber_ne`.
3. `prop:3.3` (`main.tex:810-812`) at `n = 2`: `blowupC3_two_chromaticNumber_ne`.
4. `cor:path-hom` (`main.tex:858-864`) literal `|X_i| ≥ α' n` refutation at `k = 2` via the
   Walsh–Hadamard digraph and Lindsey's lemma: `walshHadamardDigraph`,
   `walshHadamardDigraph_isLoopless`, `walshHadamardDigraph_card`,
   `walshHadamardDigraph_minOutDegree_ge`, `lindsey_zmod2`,
   `walshHadamardDigraph_bipartite_product_le`, `cor_pathHom_literal_false`,
   `cor_pathHom_literal_false_quarter`.
5. `eq:profile` (`main.tex:147-149`) unguarded `chromaticProfileExact` refutations:
   `le_chromaticProfileExact_of_lt_card`, `chromaticProfileExact_pentagons_gt_third`,
   `chromaticProfileExact_directedOddCycle_gt_half`.
6. Unguarded `lmm:og=3` (`main.tex:891-894`) and `thm:bipartite` (`main.tex:1227-1229`) without
   `N₀ ≤ n`: `lmm_og3_and_bipartite_false_fin4`, `lmm_og3_and_bipartite_false_fin8`.
-/

public section

open Finset Function

namespace Papers.arxiv_2509_07760

/-! ### 1. Proposition 3.1 at Small and Even `n` -/

section PropThreeOneErrata

/-- For every `m`, `aGraph (2 * m + 2)` has minimum out-degree `m`, which differs from
`(2 * m + 2) / 2 = m + 1`. -/
theorem aGraph_even_minOutDegree_ne (m : ℕ) :
    (aGraph (2 * m + 2)).minOutDegree = m ∧
      (aGraph (2 * m + 2)).minOutDegree ≠ (2 * m + 2) / 2 := by
  have hmin : (aGraph (2 * m + 2)).minOutDegree = m := by
    rw [aGraph_minOutDegree (by omega)]
    omega
  exact ⟨hmin, by omega⟩

/-- At `n = 4`, `δ⁺(A_4) = 1 ≠ 4 / 2`. -/
theorem aGraph_four_minOutDegree_ne :
    (aGraph 4).minOutDegree = 1 ∧ (aGraph 4).minOutDegree ≠ 4 / 2 :=
  aGraph_even_minOutDegree_ne 1

/-- At `n = 2`, `A_2` is 2-colorable, so `χ(A_2) ≠ 3`. -/
theorem aGraph_two_chromaticNumber_ne :
    (aGraph 2).toSimpleGraphInclusive.Colorable 2 ∧
      (aGraph 2).toSimpleGraphInclusive.chromaticNumber ≠ 3 := by
  have hcol : (aGraph 2).toSimpleGraphInclusive.Colorable 2 :=
    directedOddCycles_nonvacuity_even_aGraph.2.1
  exact ⟨hcol, fun h ↦ by
    have hle := hcol.chromaticNumber_le
    rw [h] at hle
    norm_num at hle⟩

end PropThreeOneErrata

/-! ### 2. Proposition 4.1 (`prop:3.2`) at `n = 2` -/

section PropThreeTwoErrata

/-- At `n = 2`, `B_2` has only the single arc `.inl 0 → .inl 1` (since `X = Y = Z = ∅`), so it
is 2-colorable and `χ(B_2) ≠ 3`. -/
theorem bGraph_two_chromaticNumber_ne :
    (bGraph 2).toSimpleGraphInclusive.Colorable 2 ∧
      (bGraph 2).toSimpleGraphInclusive.chromaticNumber ≠ 3 := by
  let c : Fin 2 ⊕ Fin ((2 - 2 + 2) / 3) ⊕ Fin ((2 - 2) / 3) ⊕
      Fin (2 - 2 - (2 - 2 + 2) / 3 - (2 - 2) / 3) → Fin 2
    | .inl u => u
    | .inr _ => 0
  have hcol : (bGraph 2).toSimpleGraphInclusive.Colorable 2 := by
    refine ⟨SimpleGraph.Coloring.mk c fun {a b} hab ↦ ?_⟩
    rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hab
    rcases hab with ⟨_, hadj | hadj⟩ <;>
      · rw [bGraph_adj] at hadj
        rcases a with u | x | y | z <;> rcases b with v | x' | y' | z' <;>
          first
          | (rcases hadj with ⟨rfl, rfl⟩; decide)
          | exact absurd x.isLt (Nat.not_lt_zero _)
          | exact absurd y.isLt (Nat.not_lt_zero _)
          | exact absurd z.isLt (Nat.not_lt_zero _)
          | exact absurd x'.isLt (Nat.not_lt_zero _)
          | exact absurd y'.isLt (Nat.not_lt_zero _)
          | exact absurd z'.isLt (Nat.not_lt_zero _)
  exact ⟨hcol, fun h ↦ by
    have hle := hcol.chromaticNumber_le
    rw [h] at hle
    norm_num at hle⟩

end PropThreeTwoErrata

/-! ### 3. Proposition 4.2 (`prop:3.3`) at `n = 2` -/

section PropThreeThreeErrata

private lemma zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  have h : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by have := a.val_lt; omega
  rcases h with h | h | h
  · left; exact ZMod.val_injective 3 (h.trans (by decide))
  · right; left; exact ZMod.val_injective 3 (h.trans (by decide))
  · right; right; exact ZMod.val_injective 3 (h.trans (by decide))

/-- At `n = 2`, `blowupC3Sizes 2 1 = 0` so only parts `0` and `2` are nonempty; hence `blowupC3 2`
is 2-colorable and `χ(blowupC3 2) ≠ 3`. -/
theorem blowupC3_two_chromaticNumber_ne :
    (blowupC3 2).toSimpleGraphInclusive.Colorable 2 ∧
      (blowupC3 2).toSimpleGraphInclusive.chromaticNumber ≠ 3 := by
  let c : (Σ i : ZMod 3, Fin (blowupC3Sizes 2 i)) → Fin 2 :=
    fun x ↦ if x.1 = 0 then 0 else 1
  have hcol : (blowupC3 2).toSimpleGraphInclusive.Colorable 2 := by
    refine ⟨SimpleGraph.Coloring.mk c fun {x y} hxy ↦ ?_⟩
    rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hxy
    rcases x with ⟨ix, kx⟩
    rcases y with ⟨iy, ky⟩
    rcases hxy with ⟨_, hadj | hadj⟩ <;>
      · rw [blowupC3_adj] at hadj
        dsimp only [c] at hadj ⊢
        rcases zmod3_cases ix with rfl | rfl | rfl <;>
          rcases zmod3_cases iy with rfl | rfl | rfl <;>
          first
          | exact absurd (kx.isLt.trans_eq (blowupC3Sizes_one 2)) (Nat.not_lt_zero _)
          | exact absurd (ky.isLt.trans_eq (blowupC3Sizes_one 2)) (Nat.not_lt_zero _)
          | exact absurd hadj (by decide)
          | simp [show (2 : ZMod 3) ≠ 0 by decide]
  exact ⟨hcol, fun h ↦ by
    have hle := hcol.chromaticNumber_le
    rw [h] at hle
    norm_num at hle⟩

end PropThreeThreeErrata

/-! ### 4. Refutation of Literal `cor:path-hom` at `k = 2` via Walsh–Hadamard Digraphs -/

section CorPathHomErratum

/-- The Walsh–Hadamard digraph on nonzero vectors `x ∈ (ZMod 2)^m \ {0}`, with a directed arc
`x → y` iff `x ≠ y` and `x · y = 1` over `ZMod 2`. -/
def walshHadamardDigraph (m : ℕ) : Digraph {x : Fin m → ZMod 2 // x ≠ 0} where
  Adj x y := x ≠ y ∧ (∑ i : Fin m, x.1 i * y.1 i) = 1

lemma walshHadamardDigraph_def (m : ℕ) :
    walshHadamardDigraph m = ⟨fun x y ↦ x ≠ y ∧ (∑ i : Fin m, x.1 i * y.1 i) = 1⟩ := by
  rfl

@[simp, grind =]
theorem walshHadamardDigraph_adj (m : ℕ) (x y : {x : Fin m → ZMod 2 // x ≠ 0}) :
    (walshHadamardDigraph m).Adj x y ↔ x ≠ y ∧ (∑ i : Fin m, x.1 i * y.1 i) = 1 := by
  rfl

instance instDecidableRelWalshHadamardDigraphAdj (m : ℕ) :
    DecidableRel (walshHadamardDigraph m).Adj :=
  fun x y ↦ by rw [walshHadamardDigraph_adj]; infer_instance

/-- `walshHadamardDigraph m` is loopless for every `m`. -/
theorem walshHadamardDigraph_isLoopless (m : ℕ) : (walshHadamardDigraph m).IsLoopless :=
  fun _ h ↦ h.1 rfl

/-- `walshHadamardDigraph m` has `2 ^ m - 1` vertices. -/
theorem walshHadamardDigraph_card (m : ℕ) :
    Fintype.card {x : Fin m → ZMod 2 // x ≠ 0} = 2 ^ m - 1 := by
  classical
  let e : {x : Fin m → ZMod 2 // x ≠ 0} ≃
      ↥(Finset.univ.erase (0 : Fin m → ZMod 2)) :=
    Equiv.subtypeEquivRight fun x ↦
      (Finset.mem_erase.trans (and_iff_left (Finset.mem_univ _))).symm
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h : a.val = 0 ∨ a.val = 1 := by have := a.val_lt; omega
  rcases h with h | h
  · left; exact ZMod.val_injective 2 (h.trans (by decide))
  · right; exact ZMod.val_injective 2 (h.trans (by decide))

private lemma dot_add_basis {m : ℕ} (x y : Fin m → ZMod 2) {i₀ : Fin m} (hx : x i₀ = 1) :
    (∑ i : Fin m, x i * (y i + (if i = i₀ then (1 : ZMod 2) else 0))) =
      (∑ i : Fin m, x i * y i) + 1 := by
  have hsplit : (∑ i : Fin m, x i * (y i + (if i = i₀ then (1 : ZMod 2) else 0))) =
      (∑ i : Fin m, x i * y i) +
        ∑ i : Fin m, x i * (if i = i₀ then (1 : ZMod 2) else 0) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have he : ∑ i : Fin m, x i * (if i = i₀ then (1 : ZMod 2) else 0) = 1 := by
    have hpt : ∀ i : Fin m,
        x i * (if i = i₀ then (1 : ZMod 2) else 0) = if i = i₀ then (1 : ZMod 2) else 0 := by
      intro i
      split_ifs with hi
      · rw [hi, hx, mul_one]
      · rw [mul_zero]
    simp_rw [hpt]
    simp
  rw [hsplit, he]

/-- For `1 ≤ m`, every vertex in `walshHadamardDigraph m` has out-degree at least `2 ^ (m - 1) - 1`,
so `2 ^ (m - 1) - 1 ≤ (walshHadamardDigraph m).minOutDegree`. -/
theorem walshHadamardDigraph_minOutDegree_ge {m : ℕ} (hm : 1 ≤ m) :
    2 ^ (m - 1) - 1 ≤ (walshHadamardDigraph m).minOutDegree := by
  let v₀ : Fin m → ZMod 2 := fun _ ↦ 1
  have hv₀ : v₀ ≠ 0 := fun h ↦ by
    have h0 : v₀ ⟨0, hm⟩ = 0 := congrFun h ⟨0, hm⟩
    dsimp [v₀] at h0
    exact absurd h0 (by decide)
  have : Nonempty {x : Fin m → ZMod 2 // x ≠ 0} := ⟨⟨v₀, hv₀⟩⟩
  rw [Digraph.le_minOutDegree_iff]
  intro x
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, x.1 i₀ ≠ 0 := Function.ne_iff.mp x.2
  have hx1 : x.1 i₀ = 1 := (zmod2_eq_zero_or_one (x.1 i₀)).resolve_left hi₀
  let e : Fin m → ZMod 2 := fun i ↦ if i = i₀ then 1 else 0
  let A₀ : Finset (Fin m → ZMod 2) := Finset.univ.filter fun y ↦ (∑ i : Fin m, x.1 i * y i) = 0
  let A₁ : Finset (Fin m → ZMod 2) := Finset.univ.filter fun y ↦ (∑ i : Fin m, x.1 i * y i) = 1
  have hdisj : Disjoint A₀ A₁ := by
    rw [Finset.disjoint_left]
    intro y hy0 hy1
    have h0 : (∑ i : Fin m, x.1 i * y i) = 0 := (Finset.mem_filter.mp hy0).2
    have h1 : (∑ i : Fin m, x.1 i * y i) = 1 := (Finset.mem_filter.mp hy1).2
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hunion : A₀ ∪ A₁ = Finset.univ := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A₀, A₁]
    exact zmod2_eq_zero_or_one _
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  have hcard_eq : A₀.card = A₁.card := by
    refine Finset.card_bij (fun y _ ↦ y + e) (fun y hy ↦ ?_) (fun y₁ _ y₂ _ h ↦ ?_)
      (fun z hz ↦ ?_)
    · have hy0 : (∑ i : Fin m, x.1 i * y i) = 0 := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [e, Pi.add_apply, hy0] using dot_add_basis x.1 y hx1
    · exact add_right_cancel h
    · have hz1 : (∑ i : Fin m, x.1 i * z i) = 1 := (Finset.mem_filter.mp hz).2
      refine ⟨z + e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hdot := dot_add_basis x.1 z hx1
        simp only [e, Pi.add_apply, hz1, h11] at hdot ⊢
        exact hdot
      · ext i
        rcases zmod2_eq_zero_or_one (z i) with hzi | hzi <;>
          simp only [Pi.add_apply, e, hzi] <;>
          split_ifs <;> decide
  have hsum_card : A₀.card + A₁.card = 2 ^ m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    calc 2 ^ m = 2 ^ (m - 1 + 1) := by rw [Nat.sub_add_cancel hm]
      _ = 2 * 2 ^ (m - 1) := by rw [pow_add, pow_one, mul_comm]
  have hA₁_card : A₁.card = 2 ^ (m - 1) := by omega
  let S : Finset {x : Fin m → ZMod 2 // x ≠ 0} :=
    Finset.univ.filter fun w ↦ (walshHadamardDigraph m).Adj x w
  have hsub : A₁.erase x.1 ⊆ S.image Subtype.val := by
    intro y hy
    obtain ⟨hne_x, hy1⟩ := Finset.mem_erase.mp hy
    have hy_dot : (∑ i : Fin m, x.1 i * y i) = 1 := (Finset.mem_filter.mp hy1).2
    have hy0 : y ≠ 0 := by
      intro hzero
      subst hzero
      simp at hy_dot
    have hne : x ≠ ⟨y, hy0⟩ := fun h ↦ hne_x (congrArg Subtype.val h).symm
    refine Finset.mem_image.mpr ⟨⟨y, hy0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact ⟨hne, hy_dot⟩
  have hcard_le : (A₁.erase x.1).card ≤ S.card := by
    have h1 := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ Subtype.val_injective] at h1
  have hpred : A₁.card - 1 ≤ (A₁.erase x.1).card := Finset.pred_card_le_card_erase
  have hout : S.card = (walshHadamardDigraph m).outDegree x :=
    ((walshHadamardDigraph m).outDegree_eq_card_filter x).symm
  omega

private def whWeight (m : ℕ) (x y : Fin m → ZMod 2) : ℝ :=
  if (∑ i : Fin m, x i * y i) = 0 then 1 else -1

private lemma whWeight_mul (m : ℕ) (x z y : Fin m → ZMod 2) :
    whWeight m x y * whWeight m z y = whWeight m (x + z) y := by
  have hsum : (∑ i : Fin m, (x + z) i * y i) =
      (∑ i : Fin m, x i * y i) + ∑ i : Fin m, z i * y i := by
    simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  dsimp only [whWeight]
  rw [hsum]
  rcases zmod2_eq_zero_or_one (∑ i : Fin m, x i * y i) with ha | ha <;>
    rcases zmod2_eq_zero_or_one (∑ i : Fin m, z i * y i) with hb | hb <;>
    simp [ha, hb, h11, h10]

private lemma sum_whWeight_eq (m : ℕ) (u : Fin m → ZMod 2) :
    ∑ y : Fin m → ZMod 2, whWeight m u y = if u = 0 then (2 ^ m : ℝ) else 0 := by
  by_cases hu : u = 0
  · subst hu
    have h1 : ∀ y : Fin m → ZMod 2, whWeight m 0 y = 1 := fun y ↦ by simp [whWeight]
    simp_rw [h1]
    simp [Finset.card_univ]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, u i₀ ≠ 0 := Function.ne_iff.mp hu
    have hu1 : u i₀ = 1 := (zmod2_eq_zero_or_one (u i₀)).resolve_left hi₀
    let e : Fin m → ZMod 2 := fun i ↦ if i = i₀ then 1 else 0
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hneg : ∀ y : Fin m → ZMod 2, whWeight m u (y + e) = -whWeight m u y := by
      intro y
      have hdot : (∑ i : Fin m, u i * (y + e) i) = (∑ i : Fin m, u i * y i) + 1 := by
        simpa [e, Pi.add_apply] using dot_add_basis u y hu1
      dsimp only [whWeight]
      rw [hdot]
      rcases zmod2_eq_zero_or_one (∑ i : Fin m, u i * y i) with h | h <;>
        simp [h, h11, h10]
    have hcomp : ∑ y : Fin m → ZMod 2, whWeight m u (y + e) =
        ∑ y : Fin m → ZMod 2, whWeight m u y :=
      Fintype.sum_equiv (Equiv.addRight e) _ _ fun _ ↦ rfl
    have hsum_neg : ∑ y : Fin m → ZMod 2, whWeight m u (y + e) =
        -∑ y : Fin m → ZMod 2, whWeight m u y := by
      simp_rw [hneg, Finset.sum_neg_distrib]
    linarith

private lemma sum_whWeight_mul (m : ℕ) (x z : Fin m → ZMod 2) :
    ∑ y : Fin m → ZMod 2, whWeight m x y * whWeight m z y =
      if x = z then (2 ^ m : ℝ) else 0 := by
  simp_rw [whWeight_mul]
  rw [sum_whWeight_eq]
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  have heq : (x + z = 0) ↔ x = z := by
    constructor
    · intro h
      ext i
      have hi := congrFun h i
      rw [Pi.add_apply, Pi.zero_apply] at hi
      rcases zmod2_eq_zero_or_one (x i) with hxi | hxi <;>
        rcases zmod2_eq_zero_or_one (z i) with hzi | hzi <;>
        simp [hxi, hzi, h11] at hi ⊢
    · rintro rfl
      ext i
      rw [Pi.add_apply, Pi.zero_apply]
      rcases zmod2_eq_zero_or_one (x i) with hxi | hxi <;> simp [hxi, h11]
  simp only [heq]

/-- Lindsey's lemma on `(ZMod 2)^m`: for any subsets `S, T ⊆ (ZMod 2)^m`, the squared
Walsh–Hadamard discrepancy satisfies `(∑ y ∈ T, ∑ x ∈ S, w x y)^2 ≤ |S| * 2^m * |T|`. -/
theorem lindsey_zmod2 (m : ℕ) (S T : Finset (Fin m → ZMod 2)) :
    (∑ y ∈ T, ∑ x ∈ S, if (∑ i : Fin m, x i * y i) = 0 then (1 : ℝ) else -1) ^ 2 ≤
      (#S : ℝ) * (2 ^ m : ℝ) * (#T : ℝ) := by
  change (∑ y ∈ T, ∑ x ∈ S, whWeight m x y) ^ 2 ≤ (#S : ℝ) * (2 ^ m : ℝ) * (#T : ℝ)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ ↦ (1 : ℝ))
    (fun y ↦ ∑ x ∈ S, whWeight m x y)
  have h1 : (∑ y ∈ T, (1 : ℝ) * ∑ x ∈ S, whWeight m x y) =
      ∑ y ∈ T, ∑ x ∈ S, whWeight m x y := by
    simp
  have h2 : (∑ y ∈ T, (1 : ℝ) ^ 2) = (#T : ℝ) := by
    simp
  have hsub : ∑ y ∈ T, (∑ x ∈ S, whWeight m x y) ^ 2 ≤
      ∑ y : Fin m → ZMod 2, (∑ x ∈ S, whWeight m x y) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hdiag : ∑ y : Fin m → ZMod 2, (∑ x ∈ S, whWeight m x y) ^ 2 = (#S : ℝ) * (2 ^ m : ℝ) := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ x ∈ S, ∑ y : Fin m → ZMod 2, ∑ z ∈ S, whWeight m x y * whWeight m z y
        = ∑ x ∈ S, ∑ z ∈ S, ∑ y : Fin m → ZMod 2, whWeight m x y * whWeight m z y :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ x ∈ S, ∑ z ∈ S, (if x = z then (2 ^ m : ℝ) else 0) :=
            Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦
              sum_whWeight_mul m x z
      _ = ∑ x ∈ S, (if x ∈ S then (2 ^ m : ℝ) else 0) :=
            Finset.sum_congr rfl fun x _ ↦ by simp
      _ = ∑ _x ∈ S, (2 ^ m : ℝ) :=
            Finset.sum_congr rfl fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h
      _ = (#S : ℝ) * (2 ^ m : ℝ) := by simp
  rw [h1, h2] at hcs
  have hT_nonneg : (0 : ℝ) ≤ (#T : ℝ) := Nat.cast_nonneg _
  calc (∑ y ∈ T, ∑ x ∈ S, whWeight m x y) ^ 2
      ≤ (#T : ℝ) * ∑ y ∈ T, (∑ x ∈ S, whWeight m x y) ^ 2 := hcs
    _ ≤ (#T : ℝ) * ∑ y : Fin m → ZMod 2, (∑ x ∈ S, whWeight m x y) ^ 2 :=
        mul_le_mul_of_nonneg_left hsub hT_nonneg
    _ = (#T : ℝ) * ((#S : ℝ) * (2 ^ m : ℝ)) := by rw [hdiag]
    _ = (#S : ℝ) * (2 ^ m : ℝ) * (#T : ℝ) := by ring

/-- Any complete bipartite subgraph `X₁ → X₂` inside `walshHadamardDigraph m` satisfies
`|X₁| * |X₂| ≤ 2^m`. -/
theorem walshHadamardDigraph_bipartite_product_le (m : ℕ)
    (X₁ X₂ : Finset {x : Fin m → ZMod 2 // x ≠ 0})
    (hadj : ∀ u ∈ X₁, ∀ v ∈ X₂, (walshHadamardDigraph m).Adj u v) :
    (#X₁ : ℝ) * (#X₂ : ℝ) ≤ (2 ^ m : ℝ) := by
  by_cases h1 : X₁.card = 0
  · simp [h1]
  by_cases h2 : X₂.card = 0
  · simp [h2]
  let S : Finset (Fin m → ZMod 2) := X₁.image Subtype.val
  let T : Finset (Fin m → ZMod 2) := X₂.image Subtype.val
  have hS_card : S.card = X₁.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hT_card : T.card = X₂.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hlind := lindsey_zmod2 m S T
  have hsum : (∑ y ∈ T, ∑ x ∈ S,
      if (∑ i : Fin m, x i * y i) = 0 then (1 : ℝ) else -1) = -((#S : ℝ) * (#T : ℝ)) := by
    have hpt : ∀ y ∈ T, ∀ x ∈ S,
        (if (∑ i : Fin m, x i * y i) = 0 then (1 : ℝ) else -1) = (-1 : ℝ) := by
      intro y hy x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      have hdot : (∑ i : Fin m, u.1 i * v.1 i) = 1 :=
        ((walshHadamardDigraph_adj m u v).mp (hadj u hu v hv)).2
      rw [hdot]
      simp
    calc (∑ y ∈ T, ∑ x ∈ S, if (∑ i : Fin m, x i * y i) = 0 then (1 : ℝ) else -1)
        = ∑ y ∈ T, ∑ _x ∈ S, (-1 : ℝ) :=
            Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun x hx ↦ hpt y hy x hx
      _ = -((#S : ℝ) * (#T : ℝ)) := by simp; ring
  rw [hsum, neg_sq, hS_card, hT_card] at hlind
  have hpos₁ : (0 : ℝ) < (#X₁ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h1)
  have hpos₂ : (0 : ℝ) < (#X₂ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h2)
  have hpos : (0 : ℝ) < (#X₁ : ℝ) * (#X₂ : ℝ) := mul_pos hpos₁ hpos₂
  exact le_of_mul_le_mul_right (by linarith [hlind] :
    ((#X₁ : ℝ) * (#X₂ : ℝ)) * ((#X₁ : ℝ) * (#X₂ : ℝ)) ≤
      (2 ^ m : ℝ) * ((#X₁ : ℝ) * (#X₂ : ℝ))) hpos

/-- Refutation of the literal `cor:path-hom` statement (`main.tex:858-864`) already at `k = 2`,
for every `0 < ε < 1 / 2`, witnessed by the Walsh–Hadamard digraphs `walshHadamardDigraph m`
lifted to any universe `Type u`. -/
theorem cor_pathHom_literal_false.{u} :
    ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
      ¬ (∃ α' : ℝ, 0 < α' ∧
        ∀ {V : Type u} [Fintype V] (D : Digraph V), D.IsLoopless →
          ε * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ) →
          ∃ X₁ X₂ : Finset V, Disjoint X₁ X₂ ∧
            α' * (Fintype.card V : ℝ) ≤ (#X₁ : ℝ) ∧
            α' * (Fintype.card V : ℝ) ≤ (#X₂ : ℝ) ∧
            ∀ u ∈ X₁, ∀ v ∈ X₂, D.Adj u v) := by
  intro ε hε0 hεhalf ⟨α', hα', hclaim⟩
  have hgap : 0 < 1 / 2 - ε := by linarith
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt ((1 - ε) / (1 / 2 - ε))
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (4 / (α' ^ 2))
  let m : ℕ := max 2 (max M₁ M₂)
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hmM₁ : M₁ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hmM₂ : M₂ ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hm_pow_gt : m < 2 ^ m := Nat.lt_two_pow_self
  have h2m_gt_M₁ : (M₁ : ℝ) < (2 ^ m : ℝ) := by exact_mod_cast hmM₁.trans_lt hm_pow_gt
  have h2m_gt_M₂ : (M₂ : ℝ) < (2 ^ m : ℝ) := by exact_mod_cast hmM₂.trans_lt hm_pow_gt
  have hpow_pred : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  have hpow_m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hpow_eq : (2 ^ m : ℝ) = 2 * (2 ^ (m - 1) : ℝ) := by
    have hnat : 2 ^ m = 2 * 2 ^ (m - 1) := by
      calc 2 ^ m = 2 ^ (m - 1 + 1) := by rw [Nat.sub_add_cancel hm1]
        _ = 2 * 2 ^ (m - 1) := by rw [pow_add, pow_one, mul_comm]
    exact_mod_cast hnat
  let W := {x : Fin m → ZMod 2 // x ≠ 0}
  let e : W ≃ ULift.{u} W := Equiv.ulift.symm
  let D : Digraph (ULift.{u} W) := (walshHadamardDigraph m).mapEquiv e
  let φ : (walshHadamardDigraph m).Iso D := (walshHadamardDigraph m).isoMapEquiv e
  have hcard_eq : (Fintype.card (ULift.{u} W) : ℝ) = (2 ^ m : ℝ) - 1 := by
    rw [Fintype.card_ulift, walshHadamardDigraph_card, Nat.cast_sub hpow_m]
    simp
  have hmin_ge : (walshHadamardDigraph m).minOutDegree ≤ D.minOutDegree := by
    have hne : Nonempty (ULift.{u} W) := ⟨⟨⟨fun _ ↦ 1, fun h ↦ by
      have h0 : (1 : ZMod 2) = 0 := congrFun h ⟨0, by omega⟩
      exact absurd h0 (by decide)⟩⟩⟩
    rw [Digraph.le_minOutDegree_iff]
    intro v
    have hde := φ.outDegree_eq v.down
    have hφ : φ v.down = v := rfl
    rw [hφ] at hde
    rw [hde]
    exact (walshHadamardDigraph m).minOutDegree_le v.down
  have hdeg_ge : ε * (Fintype.card (ULift.{u} W) : ℝ) ≤ (D.minOutDegree : ℝ) := by
    have h1 : (1 - ε) / (1 / 2 - ε) < (2 ^ m : ℝ) := hM₁.trans h2m_gt_M₁
    have h2 : 1 - ε < (2 ^ m : ℝ) * (1 / 2 - ε) := (div_lt_iff₀ hgap).mp h1
    have h2' : 1 - ε < (1 / 2 : ℝ) * (2 ^ m : ℝ) - ε * (2 ^ m : ℝ) := by linarith
    have hmin_nat : ((2 ^ (m - 1) - 1 : ℕ) : ℝ) ≤ ((walshHadamardDigraph m).minOutDegree : ℝ) :=
      Nat.cast_le.mpr (walshHadamardDigraph_minOutDegree_ge hm1)
    rw [Nat.cast_sub hpow_pred, Nat.cast_one] at hmin_nat
    push_cast at hmin_nat
    have hmin_cast : ((walshHadamardDigraph m).minOutDegree : ℝ) ≤ (D.minOutDegree : ℝ) :=
      Nat.cast_le.mpr hmin_ge
    rw [hcard_eq]
    linarith
  obtain ⟨X₁, X₂, _, hX₁, hX₂, hadj⟩ :=
    hclaim D (φ.isLoopless_iff.mp (walshHadamardDigraph_isLoopless m)) hdeg_ge
  let Y₁ : Finset W := X₁.map ⟨ULift.down, ULift.down_injective⟩
  let Y₂ : Finset W := X₂.map ⟨ULift.down, ULift.down_injective⟩
  have hadjY : ∀ u ∈ Y₁, ∀ v ∈ Y₂, (walshHadamardDigraph m).Adj u v := by
    intro u hu v hv
    rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨y, hy, rfl⟩
    exact φ.map_rel_iff.mp (hadj x hx y hy)
  have hprod_le : (#X₁ : ℝ) * (#X₂ : ℝ) ≤ (2 ^ m : ℝ) := by
    simpa [Y₁, Y₂, Finset.card_map] using
      walshHadamardDigraph_bipartite_product_le m Y₁ Y₂ hadjY
  have h2m_ge2 : (2 : ℝ) ≤ (2 ^ m : ℝ) := by
    have hnat : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm1
    exact_mod_cast hnat
  have hnonneg_rhs : 0 ≤ α' * ((2 ^ m : ℝ) - 1) := by
    have : 0 ≤ (2 ^ m : ℝ) - 1 := by linarith
    exact mul_nonneg hα'.le this
  rw [hcard_eq] at hX₁ hX₂
  have hprod_ge : α' ^ 2 * ((2 ^ m : ℝ) - 1) ^ 2 ≤ (#X₁ : ℝ) * (#X₂ : ℝ) := by
    calc α' ^ 2 * ((2 ^ m : ℝ) - 1) ^ 2
        = (α' * ((2 ^ m : ℝ) - 1)) * (α' * ((2 ^ m : ℝ) - 1)) := by ring
      _ ≤ (#X₁ : ℝ) * (#X₂ : ℝ) := mul_le_mul hX₁ hX₂ hnonneg_rhs (Nat.cast_nonneg _)
  have hhalf_le : (2 ^ m : ℝ) ≤ 2 * ((2 ^ m : ℝ) - 1) := by linarith
  have h4_lt : 4 / (α' ^ 2) < (2 ^ m : ℝ) := hM₂.trans h2m_gt_M₂
  have h4_mul : 4 < α' ^ 2 * (2 ^ m : ℝ) := by
    simpa [mul_comm] using (div_lt_iff₀ (sq_pos_of_pos hα')).mp h4_lt
  have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hsq_le : (2 ^ m : ℝ) ^ 2 ≤ 4 * ((2 ^ m : ℝ) - 1) ^ 2 := by
    calc (2 ^ m : ℝ) ^ 2 ≤ (2 * ((2 ^ m : ℝ) - 1)) ^ 2 := by nlinarith
      _ = 4 * ((2 ^ m : ℝ) - 1) ^ 2 := by ring
  have hlt_pow : 4 * (2 ^ m : ℝ) < 4 * α' ^ 2 * ((2 ^ m : ℝ) - 1) ^ 2 := by
    calc 4 * (2 ^ m : ℝ) < (α' ^ 2 * (2 ^ m : ℝ)) * (2 ^ m : ℝ) :=
          mul_lt_mul_of_pos_right h4_mul h2m_pos
      _ = α' ^ 2 * (2 ^ m : ℝ) ^ 2 := by ring
      _ ≤ α' ^ 2 * (4 * ((2 ^ m : ℝ) - 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_le (sq_nonneg α')
      _ = 4 * α' ^ 2 * ((2 ^ m : ℝ) - 1) ^ 2 := by ring
  linarith

/-- Specialization of `cor_pathHom_literal_false` at `ε = 1 / 4`. -/
theorem cor_pathHom_literal_false_quarter.{u} :
    ¬ (∃ α' : ℝ, 0 < α' ∧
      ∀ {V : Type u} [Fintype V] (D : Digraph V), D.IsLoopless →
        (1 / 4 : ℝ) * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ) →
        ∃ X₁ X₂ : Finset V, Disjoint X₁ X₂ ∧
          α' * (Fintype.card V : ℝ) ≤ (#X₁ : ℝ) ∧
          α' * (Fintype.card V : ℝ) ≤ (#X₂ : ℝ) ∧
          ∀ u ∈ X₁, ∀ v ∈ X₂, D.Adj u v) :=
  cor_pathHom_literal_false.{u} (by norm_num) (by norm_num)

end CorPathHomErratum

/-! ### 5. Unguarded `chromaticProfileExact` Refutations (`eq:profile`) -/

section ChromaticProfileExactErrata

private lemma outDegree_top_loopless (n : ℕ) (v : Fin n) :
    ((⊤ : Digraph (Fin n)).loopless).outDegree v = n - 1 := by
  rw [Digraph.outDegree_eq_ncard]
  have hset : ((⊤ : Digraph (Fin n)).loopless).outNeighborSet v = ({v} : Set (Fin n))ᶜ := by
    ext w
    simp [Digraph.loopless_adj, eq_comm]
  have hs : (({v} : Set (Fin n))ᶜ) =
      ((Finset.univ.erase v : Finset (Fin n)) : Set (Fin n)) := by
    ext w
    simp
  rw [hset, hs, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

private lemma minOutDegree_top_loopless {n : ℕ} (hn : 0 < n) :
    ((⊤ : Digraph (Fin n)).loopless).minOutDegree = n - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_antisymm ?_ ?_
  · exact (((⊤ : Digraph (Fin n)).loopless).minOutDegree_le ⟨0, hn⟩).trans_eq
      (outDegree_top_loopless n _)
  · rw [Digraph.le_minOutDegree_iff]
    intro v
    rw [outDegree_top_loopless n v]

/-- For any finite pattern digraph `H` on `W` with `n < |W|` and `k < n`, the unguarded
chromatic profile satisfies `(n - 1) / n ≤ chromaticProfileExact H k`, witnessed by the complete
bidirected loopless digraph on `Fin n`. -/
theorem le_chromaticProfileExact_of_lt_card {W : Type*} [Fintype W] (H : Digraph W)
    {n k : ℕ} (hk : k < n) (hcard : n < Fintype.card W) :
    ((n - 1 : ℕ) : ℝ) / (n : ℝ) ≤ chromaticProfileExact H k := by
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  rw [chromaticProfileExact_def]
  refine le_csInf ⟨1, zero_le_one, isDirChromaticAdmissibleExact_one H k⟩ ?_
  rintro d ⟨_, hd⟩
  rw [isDirChromaticAdmissibleExact_def] at hd
  by_contra hlt
  push Not at hlt
  let D : Digraph (Fin n) := (⊤ : Digraph (Fin n)).loopless
  have hD_loop : D.IsLoopless := Digraph.isLoopless_loopless ⊤
  have hD_free : H.IsFree D := by
    rintro ⟨f⟩
    have hle := f.card_le
    rw [Fintype.card_fin] at hle
    omega
  have hD_min : D.minOutDegree = n - 1 := minOutDegree_top_loopless hn_pos
  have hD_deg : d * (n : ℝ) ≤ (D.minOutDegree : ℝ) := by
    rw [hD_min]
    exact ((lt_div_iff₀ hn_real_pos).mp hlt).le
  have hcol : D.toSimpleGraphInclusive.Colorable k := hd n D hD_loop hD_free hD_deg
  have hG : D.toSimpleGraphInclusive = (⊤ : SimpleGraph (Fin n)) := by
    dsimp [D]
    rw [← SimpleGraph.toDigraph_top_eq_loopless_top,
      SimpleGraph.toSimpleGraphInclusive_toDigraph]
  rw [hG] at hcol
  have hle_k : n ≤ k := by
    have h := hcol.card_le_of_pairwise_adj id fun i j hij ↦ hij
    simpa using h
  omega

/-- For each pentagon orientation `H ∈ {C'_5, C''_5, C'''_5}`, the literal unguarded profile
`chromaticProfileExact H 2` is at least `3 / 4 > 1 / 3`, witnessed by
`(⊤ : Digraph (Fin 4)).loopless`. -/
theorem chromaticProfileExact_pentagons_gt_third {H : Digraph (ZMod 5)}
    (hH : H = c5OneBack ∨ H = c5TwoBack ∨ H = c5TwoSinkTwoSource) :
    3 / 4 ≤ chromaticProfileExact H 2 ∧ 1 / 3 < chromaticProfileExact H 2 := by
  have hcard : 4 < Fintype.card (ZMod 5) := by decide
  have hbound : ((4 - 1 : ℕ) : ℝ) / (4 : ℝ) ≤ chromaticProfileExact H 2 := by
    rcases hH with rfl | rfl | rfl <;> exact le_chromaticProfileExact_of_lt_card _ (by omega) hcard
  have h34 : (3 / 4 : ℝ) ≤ chromaticProfileExact H 2 := by
    simpa using hbound
  exact ⟨h34, by linarith⟩

/-- For every `ℓ ≥ 2`, the literal unguarded profile of `\overrightarrow{C}_{2ℓ+1}` satisfies
`(2ℓ - 1) / (2ℓ) ≤ chromaticProfileExact (\overrightarrow{C}_{2ℓ+1}) 2` and hence exceeds
`1 / 2`, witnessed by `(⊤ : Digraph (Fin (2 * ℓ))).loopless`. -/
theorem chromaticProfileExact_directedOddCycle_gt_half {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (2 * (ℓ : ℝ) - 1) / (2 * (ℓ : ℝ)) ≤
        chromaticProfileExact (Digraph.orientedCycle (2 * ℓ + 1) (fun _ ↦ true)) 2 ∧
      1 / 2 < chromaticProfileExact (Digraph.orientedCycle (2 * ℓ + 1) (fun _ ↦ true)) 2 := by
  have hk : 2 < 2 * ℓ := by omega
  have hcard : 2 * ℓ < Fintype.card (ZMod (2 * ℓ + 1)) := by
    rw [ZMod.card]
    omega
  have hbound := le_chromaticProfileExact_of_lt_card
    (Digraph.orientedCycle (2 * ℓ + 1) (fun _ ↦ true)) hk hcard
  have h1 : 1 ≤ 2 * ℓ := by omega
  have hcast : ((2 * ℓ - 1 : ℕ) : ℝ) / ((2 * ℓ : ℕ) : ℝ) =
      (2 * (ℓ : ℝ) - 1) / (2 * (ℓ : ℝ)) := by
    rw [Nat.cast_sub h1]
    push_cast
    rfl
  rw [hcast] at hbound
  have hlt : (1 / 2 : ℝ) < (2 * (ℓ : ℝ) - 1) / (2 * (ℓ : ℝ)) := by
    have hℓ_real : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hden : (0 : ℝ) < 2 * (ℓ : ℝ) := by linarith
    rw [lt_div_iff₀ hden]
    linarith
  exact ⟨hbound, hlt.trans_le hbound⟩

end ChromaticProfileExactErrata

/-! ### 6. Unguarded `lmm:og=3` and `thm:bipartite` Counterexamples on `Fin 4` and `Fin 8` -/

section SmallOddGirthThreeErrata

private lemma orientedCycle_five_isFree_sum_fin4 (dirs : ZMod 5 → Bool)
    (D₁ D₂ : Digraph (Fin 4)) :
    (Digraph.orientedCycle 5 dirs).IsFree (D₁.sum D₂) := by
  rintro ⟨f⟩
  have hstep : ∀ i : ZMod 5, (f (i + 1)).isLeft = (f i).isLeft := by
    intro i
    have hadj_sum : (D₁.sum D₂).Adj (f i) (f (i + 1)) ∨ (D₁.sum D₂).Adj (f (i + 1)) (f i) := by
      cases hd : dirs i
      · exact .inr (f.map_adj ((Digraph.orientedCycle_adj 5 dirs (i + 1) i).mpr
          (.inr ⟨rfl, hd⟩)))
      · exact .inl (f.map_adj ((Digraph.orientedCycle_adj 5 dirs i (i + 1)).mpr
          (.inl ⟨rfl, hd⟩)))
    have hsame : ∀ {x y : Fin 4 ⊕ Fin 4}, (D₁.sum D₂).Adj x y → x.isLeft = y.isLeft := by
      intro x y hxy
      cases x <;> cases y <;> simp at hxy ⊢
    rcases hadj_sum with h | h
    · exact (hsame h).symm
    · exact hsame h
  have hnat : ∀ k : ℕ, (f (k : ZMod 5)).isLeft = (f 0).isLeft :=
    Nat.rec rfl fun k hk ↦ by simpa [Nat.cast_succ] using (hstep k).trans hk
  have hall : ∀ i : ZMod 5, (f i).isLeft = (f 0).isLeft := fun i ↦ by
    simpa [ZMod.natCast_zmod_val] using hnat i.val
  cases h0 : (f 0).isLeft
  · let g : ZMod 5 → Fin 4 := fun i ↦ match f i with | .inl _ => 0 | .inr b => b
    have hinr : ∀ i : ZMod 5, f i = .inr (g i) := by
      intro i
      have hi : (f i).isLeft = false := (hall i).trans h0
      cases hfi : f i with
      | inl _ => simp [hfi] at hi
      | inr b => simp [g, hfi]
    have hginj : Function.Injective g := by
      intro i j hij
      apply f.injective
      rw [hinr i, hinr j, hij]
    have hcard := Fintype.card_le_of_injective g hginj
    simp at hcard
  · let g : ZMod 5 → Fin 4 := fun i ↦ match f i with | .inl a => a | .inr _ => 0
    have hinl : ∀ i : ZMod 5, f i = .inl (g i) := by
      intro i
      have hi : (f i).isLeft = true := (hall i).trans h0
      cases hfi : f i with
      | inl a => simp [g, hfi]
      | inr _ => simp [hfi] at hi
    have hginj : Function.Injective g := by
      intro i j hij
      apply f.injective
      rw [hinl i, hinl j, hij]
    have hcard := Fintype.card_le_of_injective g hginj
    simp at hcard

/-- Counterexample to the unguarded `lmm:og=3` (`main.tex:891-894`) and `thm:bipartite`
(`main.tex:1227-1229`) on `n = 4`: `K₄ := (⊤ : Digraph (Fin 4)).loopless` is loopless, has
`oddGirth = 3`, satisfies `δ⁺(K₄) = 3 > (1/3 + 1/3) * 4`, is `{C'_5, C''_5, C'''_5}`-free, and is
not 2-colorable. -/
theorem lmm_og3_and_bipartite_false_fin4 :
    let K₄ : Digraph (Fin 4) := (⊤ : Digraph (Fin 4)).loopless
    K₄.IsLoopless ∧
      K₄.toSimpleGraphInclusive.oddGirth = 3 ∧
      K₄.minOutDegree = 3 ∧
      (1 / 3 + 1 / 3 : ℝ) * (Fintype.card (Fin 4) : ℝ) < (K₄.minOutDegree : ℝ) ∧
      c5OneBack.IsFree K₄ ∧
      c5TwoBack.IsFree K₄ ∧
      c5TwoSinkTwoSource.IsFree K₄ ∧
      ¬ K₄.toSimpleGraphInclusive.Colorable 2 := by
  intro K₄
  have hG : K₄.toSimpleGraphInclusive = (⊤ : SimpleGraph (Fin 4)) := by
    dsimp [K₄]
    rw [← SimpleGraph.toDigraph_top_eq_loopless_top,
      SimpleGraph.toSimpleGraphInclusive_toDigraph]
  have hmin : K₄.minOutDegree = 3 := minOutDegree_top_loopless (n := 4) (by omega)
  have hodd : K₄.toSimpleGraphInclusive.oddGirth = 3 := by
    rw [hG]
    exact SimpleGraph.oddGirth_top (by
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      norm_num)
  have hfree : ∀ {H : Digraph (ZMod 5)}, H.IsFree K₄ := by
    intro H ⟨f⟩
    have hle := f.card_le
    simp at hle
  have hnotcol : ¬ K₄.toSimpleGraphInclusive.Colorable 2 := by
    intro hcol
    rw [hG] at hcol
    have hle := hcol.card_le_of_pairwise_adj id fun i j hij ↦ hij
    simp at hle
  refine ⟨Digraph.isLoopless_loopless ⊤, hodd, hmin, ?_, hfree, hfree, hfree, hnotcol⟩
  rw [Fintype.card_fin, hmin]
  norm_num

/-- Counterexample to the unguarded `lmm:og=3` (`main.tex:891-894`) and `thm:bipartite`
(`main.tex:1227-1229`) on `n = 8` (and showing no small `N₀ ≤ 7` suffices for `ε = 1 / 48`):
`K₄ ⊔ K₄` on `Fin 4 ⊕ Fin 4` is loopless, has `oddGirth = 3`, satisfies
`δ⁺ = 3 > (1/3 + 1/48) * 8`, is `{C'_5, C''_5, C'''_5}`-free, and is not 2-colorable. -/
theorem lmm_og3_and_bipartite_false_fin8 :
    let K₄ : Digraph (Fin 4) := (⊤ : Digraph (Fin 4)).loopless
    let D : Digraph (Fin 4 ⊕ Fin 4) := K₄.sum K₄
    D.IsLoopless ∧
      D.toSimpleGraphInclusive.oddGirth = 3 ∧
      D.minOutDegree = 3 ∧
      (1 / 3 + 1 / 48 : ℝ) * (Fintype.card (Fin 4 ⊕ Fin 4) : ℝ) < (D.minOutDegree : ℝ) ∧
      c5OneBack.IsFree D ∧
      c5TwoBack.IsFree D ∧
      c5TwoSinkTwoSource.IsFree D ∧
      ¬ D.toSimpleGraphInclusive.Colorable 2 := by
  intro K₄ D
  have hloop : D.IsLoopless := by
    intro x hx
    rcases x with a | b
    · exact Digraph.isLoopless_loopless ⊤ a hx
    · exact Digraph.isLoopless_loopless ⊤ b hx
  have hpair : Pairwise fun i j : Fin 4 ↦
      D.toSimpleGraphInclusive.Adj (.inl i) (.inl j) := by
    intro i j hij
    rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    refine ⟨fun h ↦ hij (Sum.inl.inj h), .inl ?_⟩
    change K₄.Adj i j
    exact (Digraph.loopless_adj _ _ _).mpr ⟨trivial, hij⟩
  have hnotcol : ¬ D.toSimpleGraphInclusive.Colorable 2 := by
    intro hcol
    have hle := hcol.card_le_of_pairwise_adj Sum.inl hpair
    simp at hle
  have hodd : D.toSimpleGraphInclusive.oddGirth = 3 := by
    have h3le : 3 ≤ D.toSimpleGraphInclusive.oddGirth :=
      SimpleGraph.three_le_oddGirth hnotcol
    let w : D.toSimpleGraphInclusive.Walk (.inl 0) (.inl 0) :=
      .cons (hpair (by decide : (0 : Fin 4) ≠ 1))
        (.cons (hpair (by decide : (1 : Fin 4) ≠ 2))
          (.cons (hpair (by decide : (2 : Fin 4) ≠ 0)) .nil))
    have hw : w.IsCycle :=
      { edges_nodup := by simp [w]
        ne_nil := by simp [w]
        support_nodup := by simp [w] }
    have hle3 : D.toSimpleGraphInclusive.oddGirth ≤ 3 :=
      hw.oddGirth_le_length (by change Odd 3; decide)
    omega
  have hmin : D.minOutDegree = 3 := by
    have hout : ∀ v : Fin 4 ⊕ Fin 4, D.outDegree v = 3 := by
      intro v
      rcases v with a | b
      · rw [Digraph.outDegree_sum_inl]
        exact outDegree_top_loopless 4 a
      · rw [Digraph.outDegree_sum_inr]
        exact outDegree_top_loopless 4 b
    refine le_antisymm ?_ ?_
    · exact (D.minOutDegree_le (.inl 0)).trans_eq (hout (.inl 0))
    · rw [Digraph.le_minOutDegree_iff]
      intro v
      rw [hout v]
  refine ⟨hloop, hodd, hmin, ?_,
    by rw [c5OneBack_def]; exact orientedCycle_five_isFree_sum_fin4 _ K₄ K₄,
    by rw [c5TwoBack_def]; exact orientedCycle_five_isFree_sum_fin4 _ K₄ K₄,
    by rw [c5TwoSinkTwoSource_def]; exact orientedCycle_five_isFree_sum_fin4 _ K₄ K₄,
    hnotcol⟩
  rw [Fintype.card_sum, Fintype.card_fin, hmin]
  norm_num

end SmallOddGirthThreeErrata

end Papers.arxiv_2509_07760
