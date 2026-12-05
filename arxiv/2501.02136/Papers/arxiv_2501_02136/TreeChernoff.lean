module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Ronitt Rubinfeld, Mihir
   Singhal, "Locally computing edge orientations", arXiv:2501.02136,
   https://arxiv.org/abs/2501.02136. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02136.Defs
public import Papers.arxiv_2501_02136.Traversal
public import Papers.arxiv_2501_02136.UnboundedMedium
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.PMF.Coin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tree percolation Chernoff bound (`prop:tree-chernoff`)

This module formalizes the concentration bound on connected component sizes in independent edge
percolation on bounded-degree forests (`arXiv:2501.02136`, Section 4.1):

* `Papers.arxiv_2501_02136.edgePercolationPMF`: independent Bernoulli(`p`) edge-keeping
  distribution on `EdgeQuery n → Bool`.
* `Papers.arxiv_2501_02136.percolatedGraph`: subgraph of kept edges.
* `Papers.arxiv_2501_02136.claim_rooted_tree_component_tail`: the inductive MGF claim
  (`arXiv:2501.02136`, Section 4.1 Claim), proving
  `Pr[|C_r| ≥ n^{1 + log_Δ p + ε}] < exp(-n^{ε/5})` uniformly over all `Δ ≥ 2`, `p ≥ Δ^{-1 + ε}`,
  bounded-degree forests `G`, and roots `r` for all sufficiently large `n ≥ N(ε)`.
* `Papers.arxiv_2501_02136.prop_tree_chernoff`: Proposition 4.2 (`prop:tree-chernoff`),
  bounding the probability that any connected component exceeds `n^{1 + log_Δ p + ε}` by
  `n * exp(-n^{ε/5})` (and hence `≤ n^{-c}` for any `c ≥ 0` and sufficiently large `n`).
* `Papers.arxiv_2501_02136.uniform_color_indicator_eq_edgePercolation`: exact distributional
  identification between a single color class of a uniform `r`-coloring of edges and
  `edgePercolationPMF n ⟨1 / r, _⟩`.
-/

public section

namespace Papers.arxiv_2501_02136

open SimpleGraph
open scoped ENNReal

/-! ### Edge percolation model and color-class identification -/

/-- Independent Bernoulli(`p`) edge percolation distribution on `EdgeQuery n → Bool`. -/
noncomputable def edgePercolationPMF (n : ℕ) (p : Set.Icc (0 : ℝ) 1) : PMF (EdgeQuery n → Bool) :=
  Cslib.Probability.PMF.pi fun _ : EdgeQuery n ↦ Cslib.Probability.PMF.coin p

/-- The percolated subgraph retaining edges `q` where `keep q = true`. -/
def percolatedGraph {n : ℕ} (G : SimpleGraph (Fin n)) (keep : EdgeQuery n → Bool) :
    SimpleGraph (Fin n) :=
  filteredGraph G keep (fun _ ↦ true)

/-- `percolatedGraph` agrees with `filteredGraph` when all vertices are active. -/
theorem percolatedGraph_eq_filteredGraph {n : ℕ} (G : SimpleGraph (Fin n))
    (keep : EdgeQuery n → Bool) :
    percolatedGraph G keep = filteredGraph G keep (fun _ ↦ true) := by
  unfold percolatedGraph
  rfl

/-- Adjacency characterization for `percolatedGraph`. -/
theorem percolatedGraph_adj {n : ℕ} (G : SimpleGraph (Fin n)) (keep : EdgeQuery n → Bool)
    (u v : Fin n) :
    (percolatedGraph G keep).Adj u v ↔
      G.Adj u v ∧ ∃ h : u ≠ v, keep (EdgeQuery.ofNe h) = true := by
  rw [percolatedGraph, filteredGraph_adj]
  simp

/-- Percolating an acyclic graph preserves acyclicity. -/
theorem percolatedGraph_isAcyclic {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    (keep : EdgeQuery n → Bool) : (percolatedGraph G keep).IsAcyclic :=
  filteredGraph_isAcyclic hG keep (fun _ ↦ true)

/-- Restricting a uniform `r`-coloring of edges to the indicator of a fixed color `c₀ : Fin r`
produces the exact `edgePercolationPMF n ⟨1 / r, _⟩` distribution. -/
theorem uniform_color_indicator_eq_edgePercolation {n r : ℕ} [NeZero r] (c₀ : Fin r) :
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
    have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (NeZero.pos r))
    have hp : (1 / (r : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hr_pos).mpr hr_ge1⟩
    (Cslib.Probability.PMF.uniformOfFintype (EdgeQuery n → Fin r)).map
        (fun col (q : EdgeQuery n) ↦ decide (col q = c₀)) =
      edgePercolationPMF n ⟨1 / (r : ℝ), hp⟩ := by
  intro hr_pos hr_ge1 hp
  rw [← Cslib.Probability.PMF.pi_uniformOfFintype, edgePercolationPMF,
    ← Cslib.Probability.PMF.pi_map (f := fun (_ : EdgeQuery n) (c : Fin r) ↦ decide (c = c₀))]
  congr 1
  funext _
  ext b
  rw [Cslib.Probability.PMF.coin_apply, PMF.map_apply]
  rw [tsum_fintype]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
  cases b with
  | true =>
      have hsum : ∑ a : Fin r, (if true = decide (a = c₀) then ((r : ℝ≥0∞))⁻¹ else 0) =
          ((r : ℝ≥0∞))⁻¹ := by
        simp
      simp only [hsum, ↓reduceIte, one_div, ENNReal.ofReal_inv_of_pos hr_pos,
        ENNReal.ofReal_natCast]
  | false =>
      have hsum : ∑ a : Fin r, (if false = decide (a = c₀) then ((r : ℝ≥0∞))⁻¹ else 0) =
          ((r - 1 : ℕ) : ℝ≥0∞) * ((r : ℝ≥0∞))⁻¹ := by
        have hrew : ∀ a : Fin r,
            (if false = decide (a = c₀) then ((r : ℝ≥0∞))⁻¹ else 0) =
            (if a ∈ Finset.univ.erase c₀ then ((r : ℝ≥0∞))⁻¹ else 0) := by
          intro a; by_cases h : a = c₀ <;> simp [h]
        simp_rw [hrew, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [hsum]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsub : (1 : ℝ) - 1 / (r : ℝ) = ((r - 1 : ℕ) : ℝ) * ((r : ℝ))⁻¹ := by
        have hr1 : 1 ≤ r := NeZero.pos r
        rw [Nat.cast_sub hr1, Nat.cast_one]
        field_simp
      rw [hsub, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_inv_of_pos hr_pos, ENNReal.ofReal_natCast]

/-! ### Independence of disjoint coordinate functionals under product PMFs -/

/-- Sum of real point masses of a finite `PMF` equals `1`. -/
private theorem sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have htsum : ∑ a : α, p a = 1 := by
    simpa [tsum_fintype] using p.tsum_coe
  have hfin : ∀ a ∈ (Finset.univ : Finset α), p a ≠ ⊤ := fun a _ ↦ p.apply_ne_top a
  rw [← ENNReal.toReal_sum hfin, htsum, ENNReal.toReal_one]

/-- Expectation of a product of two functions depending on disjoint coordinate sets under
`Cslib.Probability.PMF.pi` factors as the product of their expectations. -/
private theorem expect_mul_pi_disjoint {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α]
    (p : ι → PMF α) (A B : Finset ι) (hdisj : Disjoint A B)
    (f g : (ι → α) → ℝ)
    (hf : ∀ ω₁ ω₂, (∀ q ∈ A, ω₁ q = ω₂ q) → f ω₁ = f ω₂)
    (hg : ∀ ω₁ ω₂, (∀ q ∈ B, ω₁ q = ω₂ q) → g ω₁ = g ω₂) :
    ∑ ω : ι → α, ((Cslib.Probability.PMF.pi p) ω).toReal * (f ω * g ω) =
      (∑ ω : ι → α, ((Cslib.Probability.PMF.pi p) ω).toReal * f ω) *
      (∑ ω : ι → α, ((Cslib.Probability.PMF.pi p) ω).toReal * g ω) := by
  let e : (ι → α) ≃ ({q // q ∈ A} → α) × ({q // q ∉ A} → α) :=
    Equiv.piEquivPiSubtypeProd (· ∈ A) (fun _ ↦ α)
  let wA : ({q // q ∈ A} → α) → ℝ := fun x ↦ ∏ q : {q // q ∈ A}, (p q.1 (x q)).toReal
  let wAc : ({q // q ∉ A} → α) → ℝ := fun y ↦ ∏ q : {q // q ∉ A}, (p q.1 (y q)).toReal
  have hw_split : ∀ x y,
      ((Cslib.Probability.PMF.pi p) (e.symm (x, y))).toReal = wA x * wAc y := by
    intro x y
    rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    have hprod := Fintype.prod_subtype_mul_prod_subtype (fun q : ι ↦ q ∈ A)
      (fun q : ι ↦ (p q (e.symm (x, y) q)).toReal)
    rw [← hprod]
    have h1 : ∏ q : {q // q ∈ A}, (p q.1 (e.symm (x, y) q.1)).toReal = wA x :=
      Finset.prod_congr rfl fun q _ ↦ by
        simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, q.2]
    have h2 : ∏ q : {q // q ∉ A}, (p q.1 (e.symm (x, y) q.1)).toReal = wAc y :=
      Finset.prod_congr rfl fun q _ ↦ by
        simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, q.2]
    exact congrArg₂ (· * ·) (by convert h1) (by convert h2)
  have hsum_wA : ∑ x, wA x = 1 := by
    dsimp only [wA]
    rw [← Fintype.prod_sum (fun (q : {q // q ∈ A}) (a : α) ↦ (p q.1 a).toReal)]
    exact Finset.prod_eq_one fun q _ ↦ sum_pmf_toReal_eq_one (p q.1)
  have hsum_wAc : ∑ y, wAc y = 1 := by
    dsimp only [wAc]
    rw [← Fintype.prod_sum (fun (q : {q // q ∉ A}) (a : α) ↦ (p q.1 a).toReal)]
    exact Finset.prod_eq_one fun q _ ↦ sum_pmf_toReal_eq_one (p q.1)
  let x₀ : {q // q ∈ A} → α := fun _ ↦ Classical.arbitrary α
  let y₀ : {q // q ∉ A} → α := fun _ ↦ Classical.arbitrary α
  have hf_indep : ∀ x y, f (e.symm (x, y)) = f (e.symm (x, y₀)) := by
    intro x y
    refine hf _ _ fun q hq ↦ ?_
    simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, hq]
  have hg_indep : ∀ x y, g (e.symm (x, y)) = g (e.symm (x₀, y)) := by
    intro x y
    refine hg _ _ fun q hq ↦ ?_
    have hqA : q ∉ A := Finset.disjoint_right.mp hdisj hq
    simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, hqA]
  have hrew : ∀ h : (ι → α) → ℝ,
      ∑ ω : ι → α, ((Cslib.Probability.PMF.pi p) ω).toReal * h ω =
        ∑ x, ∑ y, wA x * wAc y * h (e.symm (x, y)) := by
    intro h
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hw_split]
  rw [hrew (fun ω ↦ f ω * g ω), hrew f, hrew g]
  have hlhs : ∑ x, ∑ y, wA x * wAc y * (f (e.symm (x, y)) * g (e.symm (x, y))) =
      (∑ x, wA x * f (e.symm (x, y₀))) * (∑ y, wAc y * g (e.symm (x₀, y))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hf_indep x y, hg_indep x y]
    ring
  have hf_side : ∑ x, ∑ y, wA x * wAc y * f (e.symm (x, y)) =
      ∑ x, wA x * f (e.symm (x, y₀)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    calc ∑ y, wA x * wAc y * f (e.symm (x, y))
        = ∑ y, wAc y * (wA x * f (e.symm (x, y₀))) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [hf_indep x y]; ring
      _ = (∑ y, wAc y) * (wA x * f (e.symm (x, y₀))) := (Finset.sum_mul ..).symm
      _ = wA x * f (e.symm (x, y₀)) := by rw [hsum_wAc, one_mul]
  have hg_side : ∑ x, ∑ y, wA x * wAc y * g (e.symm (x, y)) =
      ∑ y, wAc y * g (e.symm (x₀, y)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    calc ∑ x, wA x * wAc y * g (e.symm (x, y))
        = ∑ x, wA x * (wAc y * g (e.symm (x₀, y))) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [hg_indep x y]; ring
      _ = (∑ x, wA x) * (wAc y * g (e.symm (x₀, y))) := (Finset.sum_mul ..).symm
      _ = wAc y * g (e.symm (x₀, y)) := by rw [hsum_wA, one_mul]
  rw [hlhs, hf_side, hg_side]

/-- Expectation of a finite product of functions depending on pairwise disjoint coordinate sets
under `Cslib.Probability.PMF.pi` equals the product of their expectations. -/
private theorem expect_prod_pi_disjoint {ι κ α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α]
    (p : ι → PMF α) (I : Finset κ) (S : κ → Finset ι)
    (hdisj : Set.PairwiseDisjoint (I : Set κ) S)
    (g : κ → (ι → α) → ℝ)
    (hg : ∀ i ∈ I, ∀ ω₁ ω₂, (∀ q ∈ S i, ω₁ q = ω₂ q) → g i ω₁ = g i ω₂) :
    ∑ ω : ι → α, ((Cslib.Probability.PMF.pi p) ω).toReal * ∏ i ∈ I, g i ω =
      ∏ i ∈ I, ∑ ω : ι → α, ((Cslib.Probability.PMF.pi p) ω).toReal * g i ω := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, mul_one]
      exact sum_pmf_toReal_eq_one _
  | @insert a s ha ih =>
      have hdisj_s : Set.PairwiseDisjoint (s : Set κ) S :=
        hdisj.subset (Finset.subset_insert a s)
      have hdisj_a : Disjoint (S a) (s.biUnion S) := by
        rw [Finset.disjoint_biUnion_right]
        intro b hb
        exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb)
          (fun h ↦ ha (h ▸ hb))
      have hg_a : ∀ ω₁ ω₂, (∀ q ∈ S a, ω₁ q = ω₂ q) → g a ω₁ = g a ω₂ :=
        hg a (Finset.mem_insert_self a s)
      have hg_s : ∀ ω₁ ω₂, (∀ q ∈ s.biUnion S, ω₁ q = ω₂ q) →
          (∏ i ∈ s, g i ω₁) = ∏ i ∈ s, g i ω₂ := by
        intro ω₁ ω₂ hEq
        refine Finset.prod_congr rfl fun i hi ↦
          hg i (Finset.mem_insert_of_mem hi) ω₁ ω₂ fun q hq ↦
            hEq q (Finset.mem_biUnion.mpr ⟨i, hi, hq⟩)
      simp_rw [Finset.prod_insert ha]
      rw [expect_mul_pi_disjoint p (S a) (s.biUnion S) hdisj_a (g a) (fun ω ↦ ∏ i ∈ s, g i ω)
        hg_a hg_s,
        ih hdisj_s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-! ### Root decomposition of acyclic graphs and percolation components -/

/-- Deleting all edges incident to root `r` in an acyclic graph `G` isolates `r` and decomposes
`compVerts G r` into `{r}` together with pairwise disjoint subcomponents `compVerts Gsub c` for
each neighbor `c ∈ G.neighborFinset r`. -/
private theorem acyclic_root_decomp {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.IsAcyclic)
    [DecidableRel G.Adj] (r : Fin n) :
    let N := G.neighborFinset r
    let Gsub := G.deleteEdges (N.image fun c ↦ s(r, c))
    (∀ x, ¬ Gsub.Adj r x) ∧
    (∀ c ∈ N, r ∉ compVerts Gsub c) ∧
    (Set.PairwiseDisjoint (N : Set (Fin n)) fun c ↦ compVerts Gsub c) ∧
    compVerts G r = insert r (N.biUnion fun c ↦ compVerts Gsub c) := by
  classical
  intro N Gsub
  have hGsub_le : Gsub ≤ G := SimpleGraph.deleteEdges_le _
  have hiso : ∀ x, ¬ Gsub.Adj r x := by
    intro x hrx
    rw [SimpleGraph.deleteEdges_adj] at hrx
    have hxN : x ∈ N := (SimpleGraph.mem_neighborFinset G r x).mpr hrx.1
    exact hrx.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hxN, rfl⟩))
  have hr_notMem : ∀ c ∈ N, r ∉ compVerts Gsub c := by
    intro c hc hr
    have hrc : G.Adj r c := (SimpleGraph.mem_neighborFinset G r c).mp hc
    obtain ⟨w⟩ := (mem_compVerts.mp hr).symm
    cases w with
    | nil => exact hrc.ne rfl
    | @cons _ y _ hry _ => exact hiso y hry
  have hdisj : Set.PairwiseDisjoint (N : Set (Fin n)) fun c ↦ compVerts Gsub c := by
    intro c₁ hc₁ c₂ hc₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hreach : Gsub.Reachable c₁ c₂ :=
      (mem_compVerts.mp hx₁).trans (mem_compVerts.mp hx₂).symm
    obtain ⟨w0⟩ := hreach
    let w := w0.toPath
    have hr_not_supp : r ∉ w.1.support := by
      intro hrs
      have hreach_r : Gsub.Reachable c₁ r :=
        ⟨w.1.takeUntil r hrs⟩
      exact hr_notMem c₁ hc₁ (mem_compVerts.mpr hreach_r)
    have hrc₁ : G.Adj r c₁ := (SimpleGraph.mem_neighborFinset G r c₁).mp hc₁
    have hrc₂ : G.Adj r c₂ := (SimpleGraph.mem_neighborFinset G r c₂).mp hc₂
    let p₁ : G.Walk r c₂ := Walk.cons hrc₂ Walk.nil
    let p₂ : G.Walk r c₂ := Walk.cons hrc₁ (w.1.map (Hom.ofLE hGsub_le))
    have hp₁ : p₁.IsPath := by
      rw [Walk.cons_isPath_iff]
      exact ⟨Walk.IsPath.nil, by simpa using hrc₂.ne⟩
    have hp₂ : p₂.IsPath := by
      rw [Walk.cons_isPath_iff]
      refine ⟨Walk.IsPath.mk' (by simp [Walk.support_map]), ?_⟩
      simpa [Walk.support_map] using hr_not_supp
    have hEq : p₁ = p₂ :=
      congrArg Subtype.val ((hG.subsingleton_path r c₂).elim ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩)
    have hlen := congrArg Walk.length hEq
    simp only [p₁, p₂, Walk.length_cons, Walk.length_nil, Walk.length_map] at hlen
    have hne_len : w.1.length ≠ 0 := fun h0 ↦ hne (Walk.eq_of_length_eq_zero h0)
    omega
  have hcomp : compVerts G r = insert r (N.biUnion fun c ↦ compVerts Gsub c) := by
    ext x
    simp only [mem_compVerts, Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · intro hrx
      by_cases hxr : x = r
      · exact Or.inl hxr
      · right
        obtain ⟨w0⟩ := hrx
        let w := w0.toPath
        cases hcons : w.1 with
        | nil => exact absurd rfl hxr
        | @cons _ c _ hrc rest =>
            refine ⟨c, (SimpleGraph.mem_neighborFinset G r c).mpr hrc, ?_⟩
            have hw_path : (Walk.cons hrc rest).IsPath := hcons ▸ w.2
            rw [Walk.cons_isPath_iff] at hw_path
            have hr_not : r ∉ rest.support := hw_path.2
            have hlift : ∀ {a b : Fin n} (q : G.Walk a b), r ∉ q.support → Gsub.Reachable a b := by
              intro a b q
              induction q with
              | nil => intro _; exact Reachable.refl _
              | @cons a y b hay qrest ih =>
                  intro hnot
                  have ha_ne : a ≠ r := fun h ↦ hnot (by simp [h])
                  have hy_ne : y ≠ r := fun h ↦
                    hnot (by
                      rw [Walk.support_cons, List.mem_cons]
                      exact Or.inr (h ▸ qrest.start_mem_support))
                  have hay' : Gsub.Adj a y := by
                    rw [SimpleGraph.deleteEdges_adj]
                    refine ⟨hay, ?_⟩
                    simp only [Finset.mem_coe, Finset.mem_image, not_exists, not_and]
                    intro z _ hsym
                    rw [Sym2.eq_iff] at hsym
                    rcases hsym with ⟨h1, -⟩ | ⟨h1, -⟩
                    · exact ha_ne h1.symm
                    · exact hy_ne h1.symm
                  have hrest_not : r ∉ qrest.support := fun h ↦ hnot (by simp [h])
                  exact hay'.reachable.trans (ih hrest_not)
            exact hlift rest hr_not
    · rintro (hxr | ⟨c, hc, hcx⟩)
      · rw [hxr]
      · exact ((SimpleGraph.mem_neighborFinset G r c).mp hc).reachable.trans (hcx.mono hGsub_le)
  exact ⟨hiso, hr_notMem, hdisj, hcomp⟩

/-- Percolated connected component of `c` in `Gsub` depends only on `keep` restricted to
`compEdges Gsub c`. -/
private theorem compVerts_percolated_congr {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n)
    (keep₁ keep₂ : EdgeQuery n → Bool)
    (hEq : ∀ q ∈ compEdges G c, keep₁ q = keep₂ q) :
    compVerts (percolatedGraph G keep₁) c = compVerts (percolatedGraph G keep₂) c := by
  have hdir : ∀ (k₁ k₂ : EdgeQuery n → Bool),
      (∀ q ∈ compEdges G c, k₁ q = k₂ q) →
      ∀ {a b : Fin n}, a ∈ compVerts G c → (percolatedGraph G k₁).Walk a b →
        (percolatedGraph G k₂).Reachable a b := by
    intro k₁ k₂ hk a b ha w
    induction w with
    | nil => exact Reachable.refl _
    | @cons a y b hay rest ih =>
        rw [percolatedGraph, filteredGraph_adj] at hay
        have hayG : G.Adj a y := hay.1
        have hq_mem : EdgeQuery.ofNe hayG.ne ∈ compEdges G c := by
          rw [mem_compEdges]
          rcases lt_or_gt_of_ne hayG.ne with hlt | hgt
          · rw [EdgeQuery.ofNe_of_lt hlt]
            exact ⟨ha, hayG⟩
          · rw [EdgeQuery.ofNe_of_gt hgt]
            exact ⟨mem_compVerts.mpr ((mem_compVerts.mp ha).trans hayG.reachable), hayG.symm⟩
        have hay₂ : (percolatedGraph G k₂).Adj a y := by
          rw [percolatedGraph, filteredGraph_adj]
          rcases hay with ⟨h1, h2, h3, hne, hk1⟩
          refine ⟨h1, h2, h3, hne, ?_⟩
          rw [← hk _ hq_mem]
          exact hk1
        have hy : y ∈ compVerts G c :=
          mem_compVerts.mpr ((mem_compVerts.mp ha).trans hayG.reachable)
        exact hay₂.reachable.trans (ih hy)
  ext x
  simp only [mem_compVerts]
  constructor
  · rintro ⟨w⟩
    exact hdir keep₁ keep₂ hEq (self_mem_compVerts G c) w
  · rintro ⟨w⟩
    exact hdir keep₂ keep₁ (fun q hq ↦ (hEq q hq).symm) (self_mem_compVerts G c) w

/-- Percolated component cardinality decomposes over neighbors of root `r` in an acyclic graph
`G`. -/
private theorem percolated_card_decomp {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.IsAcyclic)
    [DecidableRel G.Adj] (r : Fin n) (keep : EdgeQuery n → Bool) :
    let N := G.neighborFinset r
    let Gsub := G.deleteEdges (N.image fun c ↦ s(r, c))
    (compVerts (percolatedGraph G keep) r).card =
      1 + ∑ c : N,
        if keep (EdgeQuery.ofNe ((SimpleGraph.mem_neighborFinset G r c.1).mp c.2).ne) = true then
          (compVerts (percolatedGraph Gsub keep) c.1).card
        else 0 := by
  classical
  intro N Gsub
  let H := percolatedGraph G keep
  have hH_acyc : H.IsAcyclic := filteredGraph_isAcyclic hG keep _
  obtain ⟨_, hr_not_H, hdisj_H, hcomp_H⟩ := acyclic_root_decomp H hH_acyc r
  set NH := H.neighborFinset r
  set Hsub := H.deleteEdges (NH.image fun c ↦ s(r, c))
  have hHsub_eq : Hsub = percolatedGraph Gsub keep := by
    ext a b
    simp only [Hsub, H, Gsub, percolatedGraph, SimpleGraph.deleteEdges_adj, filteredGraph_adj,
      Finset.mem_coe, Finset.mem_image, not_exists, not_and]
    constructor
    · rintro ⟨⟨hab, -, -, hne, hk⟩, hnotH⟩
      refine ⟨⟨hab, ?_⟩, trivial, trivial, hne, hk⟩
      intro z hz hsym
      apply hnotH z
      · rw [SimpleGraph.mem_neighborFinset]
        dsimp only [H, percolatedGraph]
        rw [filteredGraph_adj]
        have hrz : G.Adj r z := (SimpleGraph.mem_neighborFinset G r z).mp hz
        refine ⟨hrz, rfl, rfl, hrz.ne, ?_⟩
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hk
        · rwa [EdgeQuery.ofNe_symm]
      · exact hsym
    · rintro ⟨⟨hab, hnotG⟩, -, -, hne, hk⟩
      refine ⟨⟨hab, trivial, trivial, hne, hk⟩, ?_⟩
      intro z hz hsym
      have hrz : G.Adj r z :=
        ((filteredGraph_adj G keep _ r z).mp ((SimpleGraph.mem_neighborFinset H r z).mp hz)).1
      exact hnotG z ((SimpleGraph.mem_neighborFinset G r z).mpr hrz) hsym
  have hr_not_bi : r ∉ NH.biUnion fun c ↦ compVerts Hsub c := by
    simp only [Finset.mem_biUnion, not_exists, not_and]
    exact fun c hc ↦ hr_not_H c hc
  rw [hcomp_H, Finset.card_insert_of_notMem hr_not_bi, Finset.card_biUnion hdisj_H, hHsub_eq,
    Nat.add_comm]
  congr 1
  have hNH_eq : NH = N.filter fun c ↦
      ∃ h : r ≠ c, keep (EdgeQuery.ofNe h) = true := by
    ext c
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    dsimp only [H, percolatedGraph]
    rw [filteredGraph_adj]
    tauto
  rw [hNH_eq, Finset.sum_filter, ← Finset.sum_attach N, ← Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hrc : G.Adj r c.1 := (SimpleGraph.mem_neighborFinset G r c.1).mp c.2
  by_cases hk : keep (EdgeQuery.ofNe hrc.ne) = true
  · simp [hk, hrc.ne]
  · simp [hk, hrc.ne]

/-! ### Concavity and elementary real-analytic helpers -/

/-- Padding concavity bound for `x ↦ x ^ γ` (`0 < γ ≤ 1`) over at most `Δ` non-negative terms
summing to at most `m`. -/
private theorem sum_rpow_le_mul_div_rpow {ι : Type*} (S : Finset ι) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hcard : S.card ≤ Δ) {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le1 : γ ≤ 1)
    (sz : ι → ℕ) {m : ℕ} (hsum : ∑ i ∈ S, sz i ≤ m) :
    ∑ i ∈ S, (sz i : ℝ) ^ γ ≤ (Δ : ℝ) * ((m : ℝ) / (Δ : ℝ)) ^ γ := by
  classical
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  let e : Fin S.card ≃ S := S.equivFin.symm
  let a : Fin Δ → ℝ := fun j ↦ if hj : j.1 < S.card then (sz (e ⟨j.1, hj⟩).1 : ℝ) else 0
  have ha_nonneg : ∀ j : Fin Δ, a j ∈ Set.Ici (0 : ℝ) := by
    intro j
    change (0 : ℝ) ≤ a j
    dsimp only [a]
    split_ifs <;> positivity
  have hsum_a : ∑ j : Fin Δ, a j = ∑ i ∈ S, (sz i : ℝ) := by
    let S' : Finset (Fin Δ) := Finset.univ.filter fun j : Fin Δ ↦ j.1 < S.card
    calc ∑ j : Fin Δ, a j
        = ∑ j ∈ S', a j := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
            have hnot : ¬ j.1 < S.card := by simpa [S'] using hj
            simp [a, hnot]
      _ = ∑ i ∈ S, (sz i : ℝ) := by
            refine Finset.sum_bij (fun j hj ↦ (e ⟨j.1, (Finset.mem_filter.mp hj).2⟩).1)
              (fun j hj ↦ (e ⟨j.1, (Finset.mem_filter.mp hj).2⟩).2)
              ?_ ?_ ?_
            · intro j₁ hj₁ j₂ hj₂ hEq
              have h1 := (Finset.mem_filter.mp hj₁).2
              have h2 := (Finset.mem_filter.mp hj₂).2
              have hsub : e ⟨j₁.1, h1⟩ = e ⟨j₂.1, h2⟩ := Subtype.ext hEq
              have hfin := e.injective hsub
              exact Fin.ext (congrArg (Fin.val (n := S.card)) hfin)
            · intro i hi
              let k := e.symm ⟨i, hi⟩
              refine ⟨⟨k.1, lt_of_lt_of_le k.2 hcard⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, ?_⟩
              have hEq : e ⟨k.1, k.2⟩ = ⟨i, hi⟩ := e.apply_symm_apply ⟨i, hi⟩
              exact congrArg Subtype.val hEq
            · intro j hj
              have h1 := (Finset.mem_filter.mp hj).2
              simp [a, h1]
  have hsum_rpow_a : ∑ j : Fin Δ, (a j) ^ γ = ∑ i ∈ S, (sz i : ℝ) ^ γ := by
    let S' : Finset (Fin Δ) := Finset.univ.filter fun j : Fin Δ ↦ j.1 < S.card
    calc ∑ j : Fin Δ, (a j) ^ γ
        = ∑ j ∈ S', (a j) ^ γ := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
            have hnot : ¬ j.1 < S.card := by simpa [S'] using hj
            simp [a, hnot, Real.zero_rpow (ne_of_gt hγ_pos)]
      _ = ∑ i ∈ S, (sz i : ℝ) ^ γ := by
            refine Finset.sum_bij (fun j hj ↦ (e ⟨j.1, (Finset.mem_filter.mp hj).2⟩).1)
              (fun j hj ↦ (e ⟨j.1, (Finset.mem_filter.mp hj).2⟩).2)
              ?_ ?_ ?_
            · intro j₁ hj₁ j₂ hj₂ hEq
              have h1 := (Finset.mem_filter.mp hj₁).2
              have h2 := (Finset.mem_filter.mp hj₂).2
              exact Fin.ext (congrArg (Fin.val (n := S.card)) (e.injective (Subtype.ext hEq)))
            · intro i hi
              let k := e.symm ⟨i, hi⟩
              refine ⟨⟨k.1, lt_of_lt_of_le k.2 hcard⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, ?_⟩
              exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
            · intro j hj
              have h1 := (Finset.mem_filter.mp hj).2
              simp [a, h1]
  have hconc := (Real.concaveOn_rpow hγ_pos.le hγ_le1).le_map_sum
    (t := (Finset.univ : Finset (Fin Δ))) (w := fun _ ↦ ((Δ : ℝ))⁻¹) (p := a)
    (fun _ _ ↦ by positivity)
    (by simp [Finset.sum_const, mul_inv_cancel₀ (ne_of_gt hΔ_pos)])
    (fun j _ ↦ ha_nonneg j)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hconc
  rw [hsum_rpow_a, hsum_a] at hconc
  have hsum_r : ∑ i ∈ S, (sz i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hsum
  have hmul : ∑ i ∈ S, (sz i : ℝ) ^ γ ≤ (Δ : ℝ) * (((Δ : ℝ))⁻¹ * ∑ i ∈ S, (sz i : ℝ)) ^ γ := by
    have h1 := mul_le_mul_of_nonneg_left hconc hΔ_pos.le
    have hcancel : (Δ : ℝ) * (((Δ : ℝ))⁻¹ * ∑ i ∈ S, (sz i : ℝ) ^ γ) =
        ∑ i ∈ S, (sz i : ℝ) ^ γ := by
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hΔ_pos), one_mul]
    linarith
  refine hmul.trans ?_
  rw [inv_mul_eq_div]
  have hnonneg : 0 ≤ (∑ i ∈ S, (sz i : ℝ)) / (Δ : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hΔ_pos.le
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hnonneg (div_le_div_of_nonneg_right hsum_r hΔ_pos.le) hγ_pos.le)
    hΔ_pos.le

/-- Elementary upper bound `exp x ≤ 1 + x + 2 x^2` for `x ≤ 1 / 2`. -/
private theorem exp_le_one_add_add_two_sq {x : ℝ} (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  rw [Real.exp_neg] at h1
  have hmul : (1 - x) * Real.exp x ≤ 1 := by
    have h2 := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    rwa [inv_mul_cancel₀ (ne_of_gt hexp_pos)] at h2
  have hpoly : 1 ≤ (1 - x) * (1 + x + 2 * x ^ 2) := by nlinarith
  nlinarith

/-! ### Inductive MGF bound and Claim (Section 4.1) -/

/-- Helper extracting `q.toSym2 = s(q.u, q.v)`. -/
private theorem edgeQuery_toSym2_eq {n : ℕ} (q : EdgeQuery n) : q.toSym2 = s(q.u, q.v) := by
  have h1 := EdgeQuery.toSym2_ofNe (ne_of_lt q.lt)
  rwa [EdgeQuery.ofNe_of_lt q.lt] at h1

/-- Strong induction MGF bound (`arXiv:2501.02136`, Section 4.1): under the regime
`p ≤ exp(-2 u)` with `u = n^{-ε/5} ≤ min (1 / 16) (ε / 40)`, every acyclic graph `G` of maximum
degree at most `Δ ≥ 2` and root component size `m ≤ n` satisfies `E[exp(t * |C_r|)] ≤ 1 + f(m)`. -/
private theorem mgf_rooted_tree_le {n Δ : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hΔ : 2 ≤ Δ) (hε : 0 < ε)
    {p : Set.Icc (0 : ℝ) 1} (hp_low : (Δ : ℝ) ^ (-1 + ε) ≤ p.1)
    (hu_16 : (n : ℝ) ^ (-(ε / 5)) ≤ 1 / 16) (hu_eps : (n : ℝ) ^ (-(ε / 5)) ≤ ε / 40)
    (hp_hi : p.1 ≤ Real.exp (-2 * (n : ℝ) ^ (-(ε / 5)))) :
    let u : ℝ := (n : ℝ) ^ (-(ε / 5))
    let γ : ℝ := 1 + Real.log p.1 / Real.log (Δ : ℝ) + 2 * u / Real.log (Δ : ℝ)
    let t : ℝ := 2 * (n : ℝ) ^ (-1 - Real.log p.1 / Real.log (Δ : ℝ) - 4 * ε / 5)
    let f : ℝ → ℝ := fun m ↦ t * (n : ℝ) ^ (2 * ε / 5) * m ^ γ
    ∀ (m : ℕ), m ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsAcyclic → (∀ v, G.degree v ≤ Δ) →
        ∀ (r : Fin n), (compVerts G r).card = m →
          ∑ keep : EdgeQuery n → Bool,
              ((edgePercolationPMF n p) keep).toReal *
                Real.exp (t * ((compVerts (percolatedGraph G keep) r).card : ℝ)) ≤
            1 + f (m : ℝ) := by
  classical
  intro u γ t f
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
  have hlogΔ_ge : (1 / 2 : ℝ) ≤ Real.log (Δ : ℝ) := half_le_log_of_two_le hΔ
  have hlogΔ_pos : 0 < Real.log (Δ : ℝ) := by linarith
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hn_pos _
  have hp_pos : 0 < p.1 := lt_of_lt_of_le (Real.rpow_pos_of_pos hΔ_pos _) hp_low
  have hγ_pos : 0 < γ := by
    have hlogp : (-1 + ε) * Real.log (Δ : ℝ) ≤ Real.log p.1 := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hΔ_pos _) hp_low
      rwa [Real.log_rpow hΔ_pos] at h1
    have hdiv : -1 + ε ≤ Real.log p.1 / Real.log (Δ : ℝ) :=
      (le_div_iff₀ hlogΔ_pos).mpr hlogp
    have h2u : 0 < 2 * u / Real.log (Δ : ℝ) := by positivity
    linarith
  have hγ_le1 : γ ≤ 1 := by
    have hlogp : Real.log p.1 ≤ -2 * u := by
      have h1 := Real.log_le_log hp_pos hp_hi
      rwa [Real.log_exp] at h1
    have hdiv : Real.log p.1 / Real.log (Δ : ℝ) + 2 * u / Real.log (Δ : ℝ) ≤ 0 := by
      rw [← add_div]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hlogΔ_pos.le
    linarith
  have ht_pos : 0 < t := by positivity
  have hfn_le : f (n : ℝ) ≤ u / 2 := by
    have hfn_eq : f (n : ℝ) =
        2 * (n : ℝ) ^ (-(2 * ε / 5) + 2 * u / Real.log (Δ : ℝ)) := by
      dsimp only [f, t, γ]
      calc 2 * (n : ℝ) ^ (-1 - Real.log p.1 / Real.log (Δ : ℝ) - 4 * ε / 5) *
              (n : ℝ) ^ (2 * ε / 5) *
              (n : ℝ) ^ (1 + Real.log p.1 / Real.log (Δ : ℝ) + 2 * u / Real.log (Δ : ℝ))
          = 2 * ((n : ℝ) ^ (-1 - Real.log p.1 / Real.log (Δ : ℝ) - 4 * ε / 5) *
              (n : ℝ) ^ (2 * ε / 5) *
              (n : ℝ) ^ (1 + Real.log p.1 / Real.log (Δ : ℝ) + 2 * u / Real.log (Δ : ℝ))) := by
              ring
        _ = 2 * (n : ℝ) ^ (-(2 * ε / 5) + 2 * u / Real.log (Δ : ℝ)) := by
              rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
              congr 2; ring
    rw [hfn_eq]
    have h4u : 2 * u / Real.log (Δ : ℝ) ≤ ε / 10 := by
      rw [div_le_iff₀ hlogΔ_pos]
      nlinarith
    have hexp_le : -(2 * ε / 5) + 2 * u / Real.log (Δ : ℝ) ≤ -(3 * ε / 10) := by linarith
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hpow1 : (n : ℝ) ^ (-(2 * ε / 5) + 2 * u / Real.log (Δ : ℝ)) ≤
        (n : ℝ) ^ (-(3 * ε / 10)) := Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le
    have hsplit : (n : ℝ) ^ (-(3 * ε / 10)) = u * (n : ℝ) ^ (-(ε / 10)) := by
      dsimp only [u]
      rw [← Real.rpow_add hn_pos]
      congr 1; ring
    have hsqrt_u : (n : ℝ) ^ (-(ε / 10)) ≤ 1 / 4 := by
      have hsq : ((n : ℝ) ^ (-(ε / 10))) ^ 2 = u := by
        dsimp only [u]
        rw [← Real.rpow_natCast ((n : ℝ) ^ (-(ε / 10))) 2, ← Real.rpow_mul hn_pos.le]
        congr 1; ring
      nlinarith [Real.rpow_pos_of_pos hn_pos (-(ε / 10))]
    nlinarith
  -- Strong induction on `m`.
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro hmn G _ hG hdeg r hcard
      by_cases hm0 : m = 0
      · exfalso
        have hpos : 0 < (compVerts G r).card := Finset.card_pos.mpr ⟨r, self_mem_compVerts G r⟩
        omega
      have hm_ge1 : 1 ≤ m := by omega
      set N := G.neighborFinset r
      set Gsub := G.deleteEdges (N.image fun c ↦ s(r, c))
      have hGsub_le : Gsub ≤ G := SimpleGraph.deleteEdges_le _
      have hGsub_acyc : Gsub.IsAcyclic := hG.anti hGsub_le
      have hGsub_deg : ∀ v, Gsub.degree v ≤ Δ := by
        intro v
        have hsub : Gsub.neighborFinset v ⊆ G.neighborFinset v := fun x hx ↦
          (SimpleGraph.mem_neighborFinset G v x).mpr
            (hGsub_le ((SimpleGraph.mem_neighborFinset Gsub v x).mp hx))
        exact (Finset.card_le_card hsub).trans (hdeg v)
      obtain ⟨hiso_G, hr_not_G, hdisj_G, hcomp_G⟩ := acyclic_root_decomp G hG r
      have hsum_sub : ∑ c ∈ N, (compVerts Gsub c).card = m - 1 := by
        have hr_not_bi : r ∉ N.biUnion fun c ↦ compVerts Gsub c := by
          simp only [Finset.mem_biUnion, not_exists, not_and]
          exact fun c hc ↦ hr_not_G c hc
        have h1 : m = 1 + ∑ c ∈ N, (compVerts Gsub c).card := by
          rw [← hcard, hcomp_G, Finset.card_insert_of_notMem hr_not_bi,
            Finset.card_biUnion hdisj_G, Nat.add_comm]
        omega
      -- Root edge and edge block for each `c : N`.
      let rootEdge : N → EdgeQuery n := fun c ↦
        EdgeQuery.ofNe ((SimpleGraph.mem_neighborFinset G r c.1).mp c.2).ne
      let edgeBlock : N → Finset (EdgeQuery n) := fun c ↦
        insert (rootEdge c) (compEdges Gsub c.1)
      have hroot_not_adj : ∀ c : N, ¬ Gsub.Adj (rootEdge c).u (rootEdge c).v := by
        intro c hadj
        have hsym : s((rootEdge c).u, (rootEdge c).v) = s(r, c.1) := by
          rw [← edgeQuery_toSym2_eq (rootEdge c)]
          exact EdgeQuery.toSym2_ofNe ((SimpleGraph.mem_neighborFinset G r c.1).mp c.2).ne
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hadj' : Gsub.Adj r c.1 := by rw [← h1, ← h2]; exact hadj
          exact hiso_G c.1 hadj'
        · have hadj' : Gsub.Adj r c.1 := by rw [← h2, ← h1]; exact hadj.symm
          exact hiso_G c.1 hadj'
      have hroot_notMem : ∀ c : N, rootEdge c ∉ compEdges Gsub c.1 := fun c hmem ↦
        hroot_not_adj c (mem_compEdges.mp hmem).2
      have hblock_disj : Set.PairwiseDisjoint (Finset.univ : Finset N) edgeBlock := by
        intro c₁ _ c₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro q hq₁ hq₂
        rcases Finset.mem_insert.mp hq₁ with rfl | hq₁' <;>
          rcases Finset.mem_insert.mp hq₂ with hEq | hq₂'
        · have hsym : s(r, c₁.1) = s(r, c₂.1) := by
            have h1 := congrArg EdgeQuery.toSym2 hEq
            simpa [rootEdge, EdgeQuery.toSym2_ofNe] using h1
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨-, hcEq⟩ | ⟨hrc₂, -⟩
          · exact hne (Subtype.ext hcEq)
          · exact ((SimpleGraph.mem_neighborFinset G r c₂.1).mp c₂.2).ne hrc₂
        · exact hroot_not_adj c₁ (mem_compEdges.mp hq₂').2
        · subst hEq
          exact hroot_not_adj c₂ (mem_compEdges.mp hq₁').2
        · have h1 := (mem_compEdges.mp hq₁').1
          have h2 := (mem_compEdges.mp hq₂').1
          exact Finset.disjoint_left.mp (hdisj_G c₁.2 c₂.2 (fun h ↦ hne (Subtype.ext h))) h1 h2
      -- Factor MGF over neighbors `c : N`.
      let factor : N → (EdgeQuery n → Bool) → ℝ := fun c keep ↦
        Real.exp (t * (if keep (rootEdge c) = true then
          ((compVerts (percolatedGraph Gsub keep) c.1).card : ℝ) else 0))
      have hfactor_dep : ∀ c : N, ∀ k₁ k₂, (∀ q ∈ edgeBlock c, k₁ q = k₂ q) →
          factor c k₁ = factor c k₂ := by
        intro c k₁ k₂ hEq
        have hroot_eq : k₁ (rootEdge c) = k₂ (rootEdge c) :=
          hEq _ (Finset.mem_insert_self _ _)
        have hcomp_eq := compVerts_percolated_congr Gsub c.1 k₁ k₂
          fun q hq ↦ hEq q (Finset.mem_insert_of_mem hq)
        simp only [factor, hroot_eq, hcomp_eq]
      have hrew_exp : ∀ keep : EdgeQuery n → Bool,
          Real.exp (t * ((compVerts (percolatedGraph G keep) r).card : ℝ)) =
            Real.exp t * ∏ c : N, factor c keep := by
        intro keep
        rw [percolated_card_decomp G hG r keep, Nat.cast_add, Nat.cast_one, Nat.cast_sum,
          mul_add, mul_one, Real.exp_add, Finset.mul_sum, Real.exp_sum]
        congr 1
        refine Finset.prod_congr rfl fun c _ ↦ ?_
        dsimp only [factor, rootEdge]
        split_ifs
        · rfl
        · simp
      have hmgf_prod :
          ∑ keep : EdgeQuery n → Bool,
              ((edgePercolationPMF n p) keep).toReal *
                Real.exp (t * ((compVerts (percolatedGraph G keep) r).card : ℝ)) =
            Real.exp t * ∏ c : N,
              ∑ keep : EdgeQuery n → Bool,
                ((edgePercolationPMF n p) keep).toReal * factor c keep := by
        simp_rw [hrew_exp, ← mul_assoc]
        have hpull : ∀ keep : EdgeQuery n → Bool,
            ((edgePercolationPMF n p) keep).toReal * Real.exp t * ∏ c : N, factor c keep =
              Real.exp t * (((edgePercolationPMF n p) keep).toReal * ∏ c : N, factor c keep) := by
          intro keep; ring
        simp_rw [hpull, ← Finset.mul_sum]
        congr 1
        exact expect_prod_pi_disjoint _ Finset.univ edgeBlock hblock_disj factor
          (fun c _ ↦ hfactor_dep c)
      -- Bound each child factor `E[factor c] ≤ exp(p * f(m_c))`.
      have hchild_le : ∀ c : N,
          ∑ keep : EdgeQuery n → Bool, ((edgePercolationPMF n p) keep).toReal * factor c keep ≤
            Real.exp (p.1 * f ((compVerts Gsub c.1).card : ℝ)) := by
        intro c
        have hmc_lt : (compVerts Gsub c.1).card < m := by
          have hle : (compVerts Gsub c.1).card ≤ ∑ c' ∈ N, (compVerts Gsub c').card :=
            Finset.single_le_sum (f := fun c' ↦ (compVerts Gsub c').card)
              (fun _ _ ↦ Nat.zero_le _) c.2
          omega
        have hih := ih (compVerts Gsub c.1).card hmc_lt (by omega) Gsub hGsub_acyc hGsub_deg c.1 rfl
        have hfactor_split : ∀ keep : EdgeQuery n → Bool,
            factor c keep = 1 +
              (if keep (rootEdge c) = true then (1 : ℝ) else 0) *
                (Real.exp (t * ((compVerts (percolatedGraph Gsub keep) c.1).card : ℝ)) - 1) := by
          intro keep
          dsimp only [factor]
          split_ifs <;> simp
        have hdisj_c : Disjoint ({rootEdge c} : Finset (EdgeQuery n)) (compEdges Gsub c.1) := by
          rw [Finset.disjoint_singleton_left]
          exact hroot_notMem c
        have hind_sum :
            ∑ keep : EdgeQuery n → Bool, ((edgePercolationPMF n p) keep).toReal *
                (if keep (rootEdge c) = true then (1 : ℝ) else 0) = p.1 := by
          have h1 := Cslib.Probability.PMF.sum_pi_mul_eval
            (fun _ : EdgeQuery n ↦ Cslib.Probability.PMF.coin p) (rootEdge c)
            (fun b : Bool ↦ if b = true then (1 : ℝ) else 0)
          rw [edgePercolationPMF, h1, Fintype.sum_bool]
          simp [Cslib.Probability.PMF.coin_apply_toReal]
        have hsub_expect :
            ∑ keep : EdgeQuery n → Bool, ((edgePercolationPMF n p) keep).toReal *
                (Real.exp (t * ((compVerts (percolatedGraph Gsub keep) c.1).card : ℝ)) - 1) ≤
              f ((compVerts Gsub c.1).card : ℝ) := by
          have hrew : ∑ keep : EdgeQuery n → Bool, ((edgePercolationPMF n p) keep).toReal *
                (Real.exp (t * ((compVerts (percolatedGraph Gsub keep) c.1).card : ℝ)) - 1) =
              (∑ keep : EdgeQuery n → Bool, ((edgePercolationPMF n p) keep).toReal *
                Real.exp (t * ((compVerts (percolatedGraph Gsub keep) c.1).card : ℝ))) -
              (∑ keep : EdgeQuery n → Bool, ((edgePercolationPMF n p) keep).toReal) := by
            simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
          rw [hrew, sum_pmf_toReal_eq_one]
          linarith
        have hexp_eq :
            ∑ keep : EdgeQuery n → Bool, ((edgePercolationPMF n p) keep).toReal * factor c keep =
              1 + p.1 * (∑ keep : EdgeQuery n → Bool, ((edgePercolationPMF n p) keep).toReal *
                (Real.exp (t * ((compVerts (percolatedGraph Gsub keep) c.1).card : ℝ)) - 1)) := by
          simp_rw [hfactor_split, mul_add, mul_one, Finset.sum_add_distrib]
          rw [sum_pmf_toReal_eq_one]
          congr 1
          rw [← hind_sum]
          exact expect_mul_pi_disjoint _ {rootEdge c} (compEdges Gsub c.1) hdisj_c
            (fun keep ↦ if keep (rootEdge c) = true then (1 : ℝ) else 0)
            (fun keep ↦ Real.exp (t * ((compVerts (percolatedGraph Gsub keep) c.1).card : ℝ)) - 1)
            (fun k₁ k₂ h ↦ by simp [h _ (Finset.mem_singleton_self _)])
            (fun k₁ k₂ h ↦ by rw [compVerts_percolated_congr Gsub c.1 k₁ k₂ h])
        rw [hexp_eq]
        have hstep : 1 + p.1 * (∑ keep : EdgeQuery n → Bool,
              ((edgePercolationPMF n p) keep).toReal *
                (Real.exp (t * ((compVerts (percolatedGraph Gsub keep) c.1).card : ℝ)) - 1)) ≤
            1 + p.1 * f ((compVerts Gsub c.1).card : ℝ) := by
          have := mul_le_mul_of_nonneg_left hsub_expect p.2.1
          linarith
        exact hstep.trans
          (by linarith [Real.add_one_le_exp (p.1 * f ((compVerts Gsub c.1).card : ℝ))])
      -- Combine children via concavity and the elementary exponential bound.
      have hmgf_exp :
          ∑ keep : EdgeQuery n → Bool,
              ((edgePercolationPMF n p) keep).toReal *
                Real.exp (t * ((compVerts (percolatedGraph G keep) r).card : ℝ)) ≤
            Real.exp (t + ∑ c ∈ N, p.1 * f ((compVerts Gsub c).card : ℝ)) := by
        rw [hmgf_prod]
        have hprod_le : ∏ c : N, ∑ keep : EdgeQuery n → Bool,
              ((edgePercolationPMF n p) keep).toReal * factor c keep ≤
            ∏ c : N, Real.exp (p.1 * f ((compVerts Gsub c.1).card : ℝ)) := by
          gcongr with c _
          exact hchild_le c
        have hsum_attach : ∑ c : N, p.1 * f ((compVerts Gsub c.1).card : ℝ) =
            ∑ c ∈ N, p.1 * f ((compVerts Gsub c).card : ℝ) :=
          Finset.sum_coe_sort N fun c ↦ p.1 * f ((compVerts Gsub c).card : ℝ)
        calc Real.exp t * ∏ c : N, ∑ keep : EdgeQuery n → Bool,
                ((edgePercolationPMF n p) keep).toReal * factor c keep
            ≤ Real.exp t * ∏ c : N, Real.exp (p.1 * f ((compVerts Gsub c.1).card : ℝ)) :=
                mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
          _ = Real.exp (t + ∑ c : N, p.1 * f ((compVerts Gsub c.1).card : ℝ)) := by
                rw [← Real.exp_sum, ← Real.exp_add]
          _ = Real.exp (t + ∑ c ∈ N, p.1 * f ((compVerts Gsub c).card : ℝ)) := by
                rw [hsum_attach]
      -- Bound `∑ c ∈ N, p * f(m_c) ≤ p * Δ * f(m / Δ) = exp(-2u) * f(m)`.
      have hconc_step : ∑ c ∈ N, p.1 * f ((compVerts Gsub c).card : ℝ) ≤
          Real.exp (-2 * u) * f (m : ℝ) := by
        have hcardN : N.card ≤ Δ := hdeg r
        have hsum_le_m : ∑ c ∈ N, (compVerts Gsub c).card ≤ m := by omega
        have hrpow_le := sum_rpow_le_mul_div_rpow N (by omega : 1 ≤ Δ) hcardN hγ_pos hγ_le1
          (fun c ↦ (compVerts Gsub c).card) hsum_le_m
        have hΔγ : (Δ : ℝ) ^ γ = (Δ : ℝ) * p.1 * Real.exp (2 * u) := by
          dsimp only [γ]
          rw [Real.rpow_add hΔ_pos, Real.rpow_add hΔ_pos, Real.rpow_one]
          have h1 : (Δ : ℝ) ^ (Real.log p.1 / Real.log (Δ : ℝ)) = p.1 := by
            rw [Real.rpow_def_of_pos hΔ_pos, mul_div_cancel₀ _ (ne_of_gt hlogΔ_pos),
              Real.exp_log hp_pos]
          have h2 : (Δ : ℝ) ^ (2 * u / Real.log (Δ : ℝ)) = Real.exp (2 * u) := by
            rw [Real.rpow_def_of_pos hΔ_pos, mul_div_cancel₀ _ (ne_of_gt hlogΔ_pos)]
          rw [h1, h2]
        have hdiv_rpow : ((m : ℝ) / (Δ : ℝ)) ^ γ = (m : ℝ) ^ γ / (Δ : ℝ) ^ γ :=
          Real.div_rpow (Nat.cast_nonneg m) hΔ_pos.le γ
        have hf_eq : p.1 * ((Δ : ℝ) * f ((m : ℝ) / (Δ : ℝ))) = Real.exp (-2 * u) * f (m : ℝ) := by
          dsimp only [f]
          rw [hdiv_rpow, hΔγ, show (-2 : ℝ) * u = -(2 * u) by ring, Real.exp_neg]
          have hneΔ : (Δ : ℝ) ≠ 0 := ne_of_gt hΔ_pos
          have hnep : p.1 ≠ 0 := ne_of_gt hp_pos
          have hnee : Real.exp (2 * u) ≠ 0 := ne_of_gt (Real.exp_pos _)
          field_simp
        calc ∑ c ∈ N, p.1 * f ((compVerts Gsub c).card : ℝ)
            = p.1 * (t * (n : ℝ) ^ (2 * ε / 5)) *
                ∑ c ∈ N, ((compVerts Gsub c).card : ℝ) ^ γ := by
                dsimp only [f]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun c _ ↦ by ring
          _ ≤ p.1 * (t * (n : ℝ) ^ (2 * ε / 5)) *
                ((Δ : ℝ) * ((m : ℝ) / (Δ : ℝ)) ^ γ) :=
                mul_le_mul_of_nonneg_left hrpow_le (by positivity)
          _ = p.1 * ((Δ : ℝ) * f ((m : ℝ) / (Δ : ℝ))) := by dsimp only [f]; ring
          _ = Real.exp (-2 * u) * f (m : ℝ) := hf_eq
      -- Bound `t ≤ u^2 * f(m)` since `m ≥ 1`.
      have ht_le_u2f : t ≤ u ^ 2 * f (m : ℝ) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
        have hmγ : (1 : ℝ) ≤ (m : ℝ) ^ γ := Real.one_le_rpow hm1 hγ_pos.le
        have hu2_inv : u ^ 2 * (n : ℝ) ^ (2 * ε / 5) = 1 := by
          dsimp only [u]
          rw [← Real.rpow_natCast ((n : ℝ) ^ (-(ε / 5))) 2, ← Real.rpow_mul hn_pos.le,
            ← Real.rpow_add hn_pos]
          have hzero : -(ε / 5) * (2 : ℕ) + 2 * ε / 5 = 0 := by push_cast; ring
          rw [hzero, Real.rpow_zero]
        dsimp only [f]
        calc t = t * (u ^ 2 * (n : ℝ) ^ (2 * ε / 5)) * 1 := by rw [hu2_inv]; ring
          _ ≤ t * (u ^ 2 * (n : ℝ) ^ (2 * ε / 5)) * (m : ℝ) ^ γ :=
              mul_le_mul_of_nonneg_left hmγ (by positivity)
          _ = u ^ 2 * (t * (n : ℝ) ^ (2 * ε / 5) * (m : ℝ) ^ γ) := by ring
      -- Bound `t + exp(-2u) * f(m) ≤ (1 + u)⁻¹ * f(m)`.
      have hfm_nonneg : 0 ≤ f (m : ℝ) := by dsimp only [f]; positivity
      have hcoeff : u ^ 2 + Real.exp (-2 * u) ≤ (1 + u)⁻¹ := by
        have hexp2 : Real.exp (-2 * u) ≤ 1 - 2 * u + 2 * u ^ 2 := by
          have h1 := Real.exp_neg_le_one_sub_add_sq_div_two (show 0 ≤ 2 * u by positivity)
          have h2 : -(2 * u) = -2 * u := by ring
          rw [h2] at h1
          linarith
        have hmul : (1 + u) * (u ^ 2 + Real.exp (-2 * u)) ≤ 1 := by
          have hstep : (1 + u) * (u ^ 2 + Real.exp (-2 * u)) ≤
              (1 + u) * (1 - 2 * u + 3 * u ^ 2) := by nlinarith
          nlinarith
        rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
        linarith
      set x : ℝ := (1 + u)⁻¹ * f (m : ℝ)
      have harg_le : t + ∑ c ∈ N, p.1 * f ((compVerts Gsub c).card : ℝ) ≤ x := by
        calc t + ∑ c ∈ N, p.1 * f ((compVerts Gsub c).card : ℝ)
            ≤ u ^ 2 * f (m : ℝ) + Real.exp (-2 * u) * f (m : ℝ) := add_le_add ht_le_u2f hconc_step
          _ = (u ^ 2 + Real.exp (-2 * u)) * f (m : ℝ) := by ring
          _ ≤ (1 + u)⁻¹ * f (m : ℝ) := mul_le_mul_of_nonneg_right hcoeff hfm_nonneg
      have hfm_le_fn : f (m : ℝ) ≤ f (n : ℝ) := by
        dsimp only [f]
        have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg m) hmn_r hγ_pos.le) (by positivity)
      have hx_nonneg : 0 ≤ x := by dsimp only [x]; positivity
      have hx_le_half_u : x ≤ u / 2 := by
        have hinv_le1 : (1 + u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        have hx_le_f : x ≤ f (m : ℝ) := by
          calc x = (1 + u)⁻¹ * f (m : ℝ) := rfl
            _ ≤ 1 * f (m : ℝ) := mul_le_mul_of_nonneg_right hinv_le1 hfm_nonneg
            _ = f (m : ℝ) := one_mul _
        linarith
      have hx_le_half : x ≤ 1 / 2 := by linarith
      have hexp_x_le : Real.exp x ≤ 1 + f (m : ℝ) := by
        have h1 := exp_le_one_add_add_two_sq hx_le_half
        have h2 : 1 + x + 2 * x ^ 2 ≤ 1 + (1 + u) * x := by nlinarith
        have h3 : (1 + u) * x = f (m : ℝ) := by
          dsimp only [x]
          rw [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
        linarith
      exact hmgf_exp.trans ((Real.exp_le_exp.mpr harg_le).trans hexp_x_le)

/-- **Rooted-tree component tail claim** (`arXiv:2501.02136`, Section 4.1 Claim): for every fixed
`ε > 0`, there exists `N(ε)` such that for all `n ≥ N(ε)`, every `Δ ≥ 2`, every `n`-vertex forest
`G` of maximum degree at most `Δ`, every edge-retention probability `p ∈ [Δ^{-1 + ε}, 1]`, and
every root `r`, the percolated connected component of `r` has size at least
`n^{1 + log_Δ p + ε}` with probability strictly less than `exp(-n^{ε/5})`. -/
theorem claim_rooted_tree_component_tail {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (Δ : ℕ), 2 ≤ Δ →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsAcyclic → (∀ v, G.degree v ≤ Δ) →
      ∀ (p : Set.Icc (0 : ℝ) 1), (Δ : ℝ) ^ (-1 + ε) ≤ p.1 →
      ∀ (r : Fin n),
        ((edgePercolationPMF n p).toOuterMeasure
          {keep | (n : ℝ) ^ (1 + Real.log p.1 / Real.log (Δ : ℝ) + ε) ≤
            ((compVerts (percolatedGraph G keep) r).card : ℝ)}).toReal <
        Real.exp (-((n : ℝ) ^ (ε / 5))) := by
  let M : ℝ := max 16 (40 / ε)
  refine ⟨max 2 (Nat.ceil (M ^ (5 / ε))), ?_⟩
  intro n hn Δ hΔ G _ hG hdeg p hp_low r
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
  have hlogΔ_ge : (1 / 2 : ℝ) ≤ Real.log (Δ : ℝ) := half_le_log_of_two_le hΔ
  have hlogΔ_pos : 0 < Real.log (Δ : ℝ) := by linarith
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) (le_max_left _ _)
  have hn_ge_pow : M ^ (5 / ε) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hn))
  have ha_ge_M : M ≤ (n : ℝ) ^ (ε / 5) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hM_pos _).le hn_ge_pow
      (by positivity : 0 ≤ ε / 5)
    rw [← Real.rpow_mul hM_pos.le] at h1
    have hprod : 5 / ε * (ε / 5) = 1 := by field_simp
    rwa [hprod, Real.rpow_one] at h1
  set a : ℝ := (n : ℝ) ^ (ε / 5)
  set u : ℝ := (n : ℝ) ^ (-(ε / 5))
  have ha_ge16 : 16 ≤ a := (le_max_left _ _).trans ha_ge_M
  have ha_ge40 : 40 / ε ≤ a := (le_max_right _ _).trans ha_ge_M
  have hua : u * a = 1 := by
    dsimp only [u, a]
    rw [← Real.rpow_add hn_pos]
    simp
  have ha_pos : 0 < a := by linarith
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hn_pos _
  have hu_16 : u ≤ 1 / 16 := by nlinarith
  have hu_eps : u ≤ ε / 40 := by
    have h1 : 40 ≤ a * ε := (div_le_iff₀ hε).mp ha_ge40
    have h2 : 40 * u ≤ ε := by nlinarith
    linarith
  by_cases hp_hi : p.1 ≤ Real.exp (-2 * u)
  · -- Main case `p ≤ exp(-2 u)`: apply inductive MGF bound + Markov's inequality.
    let γ : ℝ := 1 + Real.log p.1 / Real.log (Δ : ℝ) + 2 * u / Real.log (Δ : ℝ)
    let t : ℝ := 2 * (n : ℝ) ^ (-1 - Real.log p.1 / Real.log (Δ : ℝ) - 4 * ε / 5)
    let f : ℝ → ℝ := fun m ↦ t * (n : ℝ) ^ (2 * ε / 5) * m ^ γ
    have hmgf := mgf_rooted_tree_le hn2 hΔ hε hp_low hu_16 hu_eps hp_hi
      (compVerts G r).card (by simpa using Finset.card_le_univ (compVerts G r)) G hG hdeg r rfl
    have hγ_pos : 0 < γ := by
      have hlogp : (-1 + ε) * Real.log (Δ : ℝ) ≤ Real.log p.1 := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hΔ_pos _) hp_low
        rwa [Real.log_rpow hΔ_pos] at h1
      have hdiv : -1 + ε ≤ Real.log p.1 / Real.log (Δ : ℝ) := (le_div_iff₀ hlogΔ_pos).mpr hlogp
      have h2u : 0 < 2 * u / Real.log (Δ : ℝ) := by positivity
      linarith
    have hfn_le_half : f ((compVerts G r).card : ℝ) ≤ 1 / 2 := by
      have hcard_le : ((compVerts G r).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show (compVerts G r).card ≤ n by
          simpa using Finset.card_le_univ (compVerts G r))
      have hfm_le : f ((compVerts G r).card : ℝ) ≤ f (n : ℝ) := by
        dsimp only [f]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le hγ_pos.le) (by positivity)
      have hfn_eq : f (n : ℝ) = 2 * (n : ℝ) ^ (-(2 * ε / 5) + 2 * u / Real.log (Δ : ℝ)) := by
        dsimp only [f, t, γ]
        calc 2 * (n : ℝ) ^ (-1 - Real.log p.1 / Real.log (Δ : ℝ) - 4 * ε / 5) *
                (n : ℝ) ^ (2 * ε / 5) *
                (n : ℝ) ^ (1 + Real.log p.1 / Real.log (Δ : ℝ) + 2 * u / Real.log (Δ : ℝ))
            = 2 * ((n : ℝ) ^ (-1 - Real.log p.1 / Real.log (Δ : ℝ) - 4 * ε / 5) *
                (n : ℝ) ^ (2 * ε / 5) *
                (n : ℝ) ^ (1 + Real.log p.1 / Real.log (Δ : ℝ) + 2 * u / Real.log (Δ : ℝ))) := by
                ring
          _ = 2 * (n : ℝ) ^ (-(2 * ε / 5) + 2 * u / Real.log (Δ : ℝ)) := by
                rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
                congr 2; ring
      have h4u : 2 * u / Real.log (Δ : ℝ) ≤ ε / 10 := by
        rw [div_le_iff₀ hlogΔ_pos]; nlinarith
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hpow1 : (n : ℝ) ^ (-(2 * ε / 5) + 2 * u / Real.log (Δ : ℝ)) ≤ u := by
        dsimp only [u]
        exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      linarith
    -- Markov's inequality on `E[exp(t * X)] ≤ 1 + 1/2 < 2`.
    let E : Set (EdgeQuery n → Bool) :=
      {keep | (n : ℝ) ^ (1 + Real.log p.1 / Real.log (Δ : ℝ) + ε) ≤
        ((compVerts (percolatedGraph G keep) r).card : ℝ)}
    have hmarkov : ((edgePercolationPMF n p).toOuterMeasure E).toReal * Real.exp (2 * a) ≤
        ∑ keep : EdgeQuery n → Bool,
          ((edgePercolationPMF n p) keep).toReal *
            Real.exp (t * ((compVerts (percolatedGraph G keep) r).card : ℝ)) := by
      classical
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_mul]
      refine Finset.sum_le_sum fun keep _ ↦ ?_
      split_ifs with hmem
      · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ENNReal.toReal_nonneg
        have hprod_eq : t * (n : ℝ) ^ (1 + Real.log p.1 / Real.log (Δ : ℝ) + ε) = 2 * a := by
          dsimp only [t, a]
          rw [mul_assoc, ← Real.rpow_add hn_pos]
          congr 2; ring
        have ht_nonneg : 0 ≤ t := by dsimp only [t]; positivity
        have h1 := mul_le_mul_of_nonneg_left hmem ht_nonneg
        linarith
      · rw [zero_mul]
        exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
    have hlt2 : ((edgePercolationPMF n p).toOuterMeasure E).toReal * Real.exp (2 * a) < 2 := by
      linarith
    have hexp_a : 2 < Real.exp a := by linarith [Real.add_one_le_exp a]
    have hsplit : Real.exp (2 * a) = Real.exp a * Real.exp a := by
      rw [← Real.exp_add]; congr 1; ring
    have hneg_a : Real.exp (-a) * Real.exp a = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hprob_nonneg : 0 ≤ ((edgePercolationPMF n p).toOuterMeasure E).toReal :=
      ENNReal.toReal_nonneg
    have h1 : ((edgePercolationPMF n p).toOuterMeasure E).toReal * Real.exp (2 * a) <
        Real.exp (-a) * Real.exp (2 * a) := by
      rw [hsplit] at hlt2 ⊢
      have hrhs : Real.exp (-a) * (Real.exp a * Real.exp a) = Real.exp a := by
        rw [← mul_assoc, hneg_a, one_mul]
      rw [hrhs]
      linarith
    exact lt_of_mul_lt_mul_right h1 (Real.exp_pos _).le
  · -- Degenerate large-`p` case `p > exp(-2 u)`: threshold strictly exceeds `n`, so event is empty.
    push Not at hp_hi
    have hlogp : -2 * u < Real.log p.1 := by
      have h1 := Real.log_lt_log (Real.exp_pos _) hp_hi
      rwa [Real.log_exp] at h1
    have hexp_gt1 : 1 < 1 + Real.log p.1 / Real.log (Δ : ℝ) + ε := by
      have h1 : -(ε * Real.log (Δ : ℝ)) < Real.log p.1 := by nlinarith
      have h2 : -ε < Real.log p.1 / Real.log (Δ : ℝ) := (lt_div_iff₀ hlogΔ_pos).mpr (by linarith)
      linarith
    have hthresh_gt_n : (n : ℝ) < (n : ℝ) ^ (1 + Real.log p.1 / Real.log (Δ : ℝ) + ε) := by
      have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have h1 := Real.rpow_lt_rpow_of_exponent_lt hn1 hexp_gt1
      rwa [Real.rpow_one] at h1
    have hempty : {keep : EdgeQuery n → Bool |
        (n : ℝ) ^ (1 + Real.log p.1 / Real.log (Δ : ℝ) + ε) ≤
          ((compVerts (percolatedGraph G keep) r).card : ℝ)} = ∅ := by
      ext keep
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hcard_le : ((compVerts (percolatedGraph G keep) r).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show (compVerts (percolatedGraph G keep) r).card ≤ n by
          simpa using Finset.card_le_univ (compVerts (percolatedGraph G keep) r))
      linarith
    rw [hempty]
    have h0 : ((edgePercolationPMF n p).toOuterMeasure ∅).toReal = 0 := by simp
    rw [h0]
    exact Real.exp_pos _

/-! ### Proposition 4.2 (`prop:tree-chernoff`) -/

/-- **Proposition 4.2** (`prop:tree-chernoff`, `arXiv:2501.02136`, explicit stretched-exponential
form): for every `ε > 0`, there exists `N(ε)` such that for all `n ≥ N(ε)`, `Δ ≥ 2`, `n`-vertex
forests `G` of maximum degree at most `Δ`, and `p ∈ [Δ^{-1 + ε}, 1]`, the probability that any
percolated connected component has size at least `n^{1 + log_Δ p + ε}` is at most
`n * exp(-n^{ε/5})`. -/
theorem prop_tree_chernoff_exp {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (Δ : ℕ), 2 ≤ Δ →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsAcyclic → (∀ v, G.degree v ≤ Δ) →
      ∀ (p : Set.Icc (0 : ℝ) 1), (Δ : ℝ) ^ (-1 + ε) ≤ p.1 →
        ((edgePercolationPMF n p).toOuterMeasure
          {keep | ∃ r : Fin n, (n : ℝ) ^ (1 + Real.log p.1 / Real.log (Δ : ℝ) + ε) ≤
            ((compVerts (percolatedGraph G keep) r).card : ℝ)}).toReal ≤
        (n : ℝ) * Real.exp (-((n : ℝ) ^ (ε / 5))) := by
  obtain ⟨N, hN⟩ := claim_rooted_tree_component_tail hε
  refine ⟨N, fun n hn Δ hΔ G _ hG hdeg p hp ↦ ?_⟩
  let E : Fin n → Set (EdgeQuery n → Bool) := fun r ↦
    {keep | (n : ℝ) ^ (1 + Real.log p.1 / Real.log (Δ : ℝ) + ε) ≤
      ((compVerts (percolatedGraph G keep) r).card : ℝ)}
  have hsub : {keep | ∃ r : Fin n, (n : ℝ) ^ (1 + Real.log p.1 / Real.log (Δ : ℝ) + ε) ≤
      ((compVerts (percolatedGraph G keep) r).card : ℝ)} ⊆
      ⋃ r ∈ (Finset.univ : Finset (Fin n)), E r := by
    intro keep ⟨r, hr⟩
    exact Set.mem_biUnion (Finset.mem_univ r) hr
  have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    ((edgePercolationPMF n p).toOuterMeasure.mono hsub)
  refine hmono.trans ((pmf_toOuterMeasure_biUnion_toReal_le _ Finset.univ E).trans ?_)
  calc ∑ r : Fin n, ((edgePercolationPMF n p).toOuterMeasure (E r)).toReal
      ≤ ∑ _r : Fin n, Real.exp (-((n : ℝ) ^ (ε / 5))) :=
          Finset.sum_le_sum fun r _ ↦ (hN n hn Δ hΔ G hG hdeg p hp r).le
    _ = (n : ℝ) * Real.exp (-((n : ℝ) ^ (ε / 5))) := by
          simp [Finset.sum_const, nsmul_eq_mul]

/-- Stretched-exponential domination: for any `ε > 0` and `c : ℝ`, there exists `N(ε, c)` such that
`n * exp(-n^{ε/5}) ≤ n^{-c}` for all `n ≥ N(ε, c)`. -/
theorem mul_exp_neg_rpow_le_rpow_neg {ε c : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (n : ℝ) * Real.exp (-((n : ℝ) ^ (ε / 5))) ≤ (n : ℝ) ^ (-c) := by
  let k : ℕ := Nat.ceil (5 * (c + 2) / ε)
  refine ⟨max 2 (Nat.factorial k), fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_fac : Nat.factorial k ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hk_ge : c + 2 ≤ (k : ℝ) * (ε / 5) := by
    have h1 := Nat.le_ceil (5 * (c + 2) / ε)
    have h2 : 5 * (c + 2) ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp h1
    linarith
  have hpow_le_exp : ((n : ℝ) ^ (ε / 5)) ^ k / (Nat.factorial k : ℝ) ≤
      Real.exp ((n : ℝ) ^ (ε / 5)) :=
    Real.pow_div_factorial_le_exp ((n : ℝ) ^ (ε / 5)) (Real.rpow_pos_of_pos hn_pos _).le k
  have hpow_eq : ((n : ℝ) ^ (ε / 5)) ^ k = (n : ℝ) ^ ((k : ℝ) * (ε / 5)) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (ε / 5)) k, ← Real.rpow_mul hn_pos.le]
    congr 1; ring
  have hge_nc2 : (n : ℝ) ^ (c + 2) ≤ (n : ℝ) ^ ((k : ℝ) * (ε / 5)) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 hk_ge
  have hfac_le : (Nat.factorial k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_fac
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
  have hnc1_le_exp : (n : ℝ) ^ (c + 1) ≤ Real.exp ((n : ℝ) ^ (ε / 5)) := by
    calc (n : ℝ) ^ (c + 1)
        = (n : ℝ) ^ (c + 2) / (n : ℝ) := by
            rw [eq_div_iff (ne_of_gt hn_pos), ← Real.rpow_add_one (ne_of_gt hn_pos)]
            congr 1; ring
      _ ≤ (n : ℝ) ^ (c + 2) / (Nat.factorial k : ℝ) :=
            div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hn_pos _).le hfac_pos hfac_le
      _ ≤ (n : ℝ) ^ ((k : ℝ) * (ε / 5)) / (Nat.factorial k : ℝ) :=
            div_le_div_of_nonneg_right hge_nc2 hfac_pos.le
      _ ≤ Real.exp ((n : ℝ) ^ (ε / 5)) := by rwa [← hpow_eq]
  have hmul : (n : ℝ) * Real.exp (-((n : ℝ) ^ (ε / 5))) * Real.exp ((n : ℝ) ^ (ε / 5)) =
      (n : ℝ) := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hrhs : (n : ℝ) ^ (-c) * Real.exp ((n : ℝ) ^ (ε / 5)) ≥ (n : ℝ) := by
    calc (n : ℝ)
        = (n : ℝ) ^ (-c) * (n : ℝ) ^ (c + 1) := by
            rw [← Real.rpow_add hn_pos]
            have : -c + (c + 1) = 1 := by ring
            rw [this, Real.rpow_one]
      _ ≤ (n : ℝ) ^ (-c) * Real.exp ((n : ℝ) ^ (ε / 5)) :=
            mul_le_mul_of_nonneg_left hnc1_le_exp (Real.rpow_pos_of_pos hn_pos _).le
  exact le_of_mul_le_mul_right (by linarith) (Real.exp_pos ((n : ℝ) ^ (ε / 5)))

/-- **Proposition 4.2** (`prop:tree-chernoff`, `arXiv:2501.02136`, v.h.p. form): for every fixed
`ε > 0` and confidence exponent `c : ℝ`, for all sufficiently large `n ≥ N(ε, c)`, every `Δ ≥ 2`,
every `n`-vertex forest `G` of maximum degree at most `Δ`, and every `p ∈ [Δ^{-1 + ε}, 1]`, with
probability at least `1 - n^{-c}` every percolated connected component of `G` has size at most
`n^{1 + log_Δ p + ε}`. -/
theorem prop_tree_chernoff {ε c : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (Δ : ℕ), 2 ≤ Δ →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsAcyclic → (∀ v, G.degree v ≤ Δ) →
      ∀ (p : Set.Icc (0 : ℝ) 1), (Δ : ℝ) ^ (-1 + ε) ≤ p.1 →
        1 - (n : ℝ) ^ (-c) ≤
          ((edgePercolationPMF n p).toOuterMeasure
            {keep | ∀ r : Fin n, ((compVerts (percolatedGraph G keep) r).card : ℝ) ≤
              (n : ℝ) ^ (1 + Real.log p.1 / Real.log (Δ : ℝ) + ε)}).toReal := by
  obtain ⟨N₁, hN₁⟩ := prop_tree_chernoff_exp hε
  obtain ⟨N₂, hN₂⟩ := mul_exp_neg_rpow_le_rpow_neg (c := c) hε
  refine ⟨max N₁ N₂, fun n hn Δ hΔ G _ hG hdeg p hp ↦ ?_⟩
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (edgePercolationPMF n p)
    {keep | ∀ r : Fin n, ((compVerts (percolatedGraph G keep) r).card : ℝ) ≤
      (n : ℝ) ^ (1 + Real.log p.1 / Real.log (Δ : ℝ) + ε)}
  have hsub : {keep : EdgeQuery n → Bool | ∀ r : Fin n,
      ((compVerts (percolatedGraph G keep) r).card : ℝ) ≤
        (n : ℝ) ^ (1 + Real.log p.1 / Real.log (Δ : ℝ) + ε)}ᶜ ⊆
      {keep | ∃ r : Fin n, (n : ℝ) ^ (1 + Real.log p.1 / Real.log (Δ : ℝ) + ε) ≤
        ((compVerts (percolatedGraph G keep) r).card : ℝ)} := by
    intro keep hkeep
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hkeep
    rcases hkeep with ⟨r, hr⟩
    exact ⟨r, hr.le⟩
  have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    ((edgePercolationPMF n p).toOuterMeasure.mono hsub)
  have hfail : ((edgePercolationPMF n p).toOuterMeasure
      {keep | ∀ r : Fin n, ((compVerts (percolatedGraph G keep) r).card : ℝ) ≤
        (n : ℝ) ^ (1 + Real.log p.1 / Real.log (Δ : ℝ) + ε)}ᶜ).toReal ≤ (n : ℝ) ^ (-c) :=
    hmono.trans ((hN₁ n (le_trans (le_max_left _ _) hn) Δ hΔ G hG hdeg p hp).trans
      (hN₂ n (le_trans (le_max_right _ _) hn)))
  linarith

end Papers.arxiv_2501_02136
