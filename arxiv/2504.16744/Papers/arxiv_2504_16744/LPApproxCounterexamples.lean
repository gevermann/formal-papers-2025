module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Max Ilsen,
   "Traffic-Oblivious Multi-Commodity Flow Network Design", arXiv:2504.16744,
   https://arxiv.org/abs/2504.16744, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2025.32. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16744.Defs
public import Papers.arxiv_2504_16744.LPApproxTools
public import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Network.Excess
import TauCeti.Combinatorics.Network.Flow

/-!
# Counterexamples for Unrestricted `(x, f)`-Space Basic Optimal LP Solutions

Documents and formally proves that the literal `(x, f)`-space extreme-point reading of LP (1) in
Section 5 of `arXiv:2504.16744` (`main.tex:958-1218`) admits basic optimal solutions on simple
DAGs for every `α ∈ (0, 1)` where a low edge `e ∈ L` (`0 < x*_e < α`) carries zero direct flow
(`f*_e(e) = 0`) and positive flow from another commodity `c ≠ e`, refuting:

- **Lemma 1 (`th:lp_relaxation_bound`, `main.tex:1042-1133`)** and **Corollary 4
  (`th:saturated_edges`, `main.tex:1138-1155`)**:
  `counterexample_lp_relaxation_bound_and_saturated_edges` constructs, for every `α ∈ (0, 1)`, a
  simple DAG with a basic optimal `(x, f)`-space LP solution having `0` saturated edges (`H = ∅`),
  `1` low edge `e ∈ L`, and an alternative path for `e` containing no saturated edge.
- **Theorem 4 (`th:mcfs_approx`, `main.tex:1172-1218`)**: the companion approximation-ratio
  counterexample `counterexample_lp_rounding_approx` is proved in
  `Papers.arxiv_2504_16744.LPApproxApproxCex`.

Both repairs (projected-polytope extremality in $P_x$, matching `main.tex:1055-1058`, and
`(x, f)`-space basic optimal solutions with direct flow on low edges, achieved by maximizing
`∑ e, f_e(e)` over the optimal face) are proved unconditionally in
`Papers.arxiv_2504_16744.LPApprox`.
-/

public section

namespace Papers.arxiv_2504_16744

open scoped BigOperators
open TauCeti

/-! ### Counterexample 1: Lemma 1 (`th:lp_relaxation_bound`) & Corollary 4 (`th:saturated_edges`) -/

/-- Vertex type for Counterexample 1: `w`, path vertices `p 0, …, p r` (with `s = p 0`,
`t = p r`), and `z`. -/
inductive Cex1Vertex (r : ℕ) : Type
  /-- Outer source vertex `w`. -/
  | w
  /-- Internal path vertices `p_0, ..., p_r`. -/
  | p (i : Fin (r + 1))
  /-- Outer sink vertex `z`. -/
  | z
  deriving DecidableEq

/-- Equivalence `Cex1Vertex r ≃ Option (Option (Fin (r + 1)))` giving `Fintype`. -/
@[expose] def cex1VertexEquiv (r : ℕ) : Cex1Vertex r ≃ Option (Option (Fin (r + 1))) where
  toFun
    | .w => none
    | .z => some none
    | .p i => some (some i)
  invFun
    | none => .w
    | some none => .z
    | some (some i) => .p i
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with _ | (_ | i) <;> rfl

private local instance instFintypeCex1Vertex (r : ℕ) : Fintype (Cex1Vertex r) :=
  Fintype.ofEquiv _ (cex1VertexEquiv r).symm

private def cex1Adj (r : ℕ) : Cex1Vertex r → Cex1Vertex r → Prop
  | .w, .p i => i.1 = 0
  | .p i, .z => i.1 = r
  | .w, .z => True
  | .p i, .p j => (i.1 = 0 ∧ j.1 = r) ∨ j.1 = i.1 + 1
  | _, _ => False

private def cex1Layer {r : ℕ} : Cex1Vertex r → ℕ
  | .w => 0
  | .p i => i.1 + 1
  | .z => r + 2

private theorem cex1Layer_lt_of_adj {r : ℕ} (hr : 1 ≤ r) {u v : Cex1Vertex r} (h : cex1Adj r u v) :
    cex1Layer u < cex1Layer v := by
  cases u with
  | w => cases v <;> simp [cex1Adj, cex1Layer] at h ⊢
  | p i =>
    cases v with
    | w => simp [cex1Adj] at h
    | p j =>
      simp only [cex1Adj, cex1Layer] at h ⊢
      rcases h with ⟨h0, hr'⟩ | hsucc <;> omega
    | z =>
      simp only [cex1Adj, cex1Layer] at h ⊢
      omega
  | z => cases v <;> simp [cex1Adj] at h

private def cex1BuildPath (r : ℕ) : ∀ (m : ℕ) (hm : m ≤ r),
    ArrowWalk (fun u v : Cex1Vertex r ↦ PLift (cex1Adj r u v))
      (Cex1Vertex.p ⟨0, Nat.zero_lt_succ r⟩) (Cex1Vertex.p ⟨m, Nat.lt_succ_of_le hm⟩)
  | 0, _ => ArrowWalk.nil (Cex1Vertex.p ⟨0, Nat.zero_lt_succ r⟩)
  | m + 1, hm =>
    (cex1BuildPath r m (Nat.le_of_succ_le hm)).cons ⟨Or.inr rfl⟩

/-- **Counterexample to Lemma 1 (`th:lp_relaxation_bound`) and Corollary 4 (`th:saturated_edges`)
under literal `(x, f)`-space basic optimal solutions**: for every `α ∈ (0, 1)`, there exists a
finite simple capacitated DAG `G` and an extreme point `s = (x*, f*)` of the `(x, f)`-space LP
polytope minimizing `∑ e, x_e` such that `|saturatedEdges x*| = 0 < |lowEdges α x*|`, and some low
edge `e ∈ lowEdges α x*` has a simple alternative path `p` with positive `f*_e`-flow and zero
saturated edges. -/
theorem counterexample_lp_relaxation_bound_and_saturated_edges {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
    {α : K} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : CapacitatedDigraph.{_, 0, 0} K V) (_ : ∀ u v, Fintype (G.Hom u v))
      (s : G.LPState) (e : G.Edge) (p : ArrowWalk G.Hom e.1 e.2.1),
      G.IsSimple ∧ G.IsDAG ∧
      G.IsBasicLPOptimal α s ∧
      (G.saturatedEdges s.1).card < (G.lowEdges α s.1).card ∧
      e ∈ G.lowEdges α s.1 ∧
      p.IsPath ∧ e ∉ p.arrows ∧ (∀ a ∈ p.arrows, 0 < s.2 e a) ∧
      (∀ a ∈ p.arrows, s.1 a ≠ 1) := by
  classical
  let r : ℕ := Nat.ceil (α / (1 - α)) + 2
  have hr2 : 2 ≤ r := Nat.le_add_left 2 _
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  have hr_pos : (0 : K) < (r : K) := by positivity
  have hr_ge2 : (2 : K) ≤ (r : K) := by exact_mod_cast hr2
  have hr_gt : α / (1 - α) < (r : K) := by
    have h1 : α / (1 - α) ≤ (Nat.ceil (α / (1 - α)) : K) := Nat.le_ceil _
    have h2 : (r : K) = (Nat.ceil (α / (1 - α)) : K) + 2 := by simp [r]
    linarith
  have hα_div_r_lt : α / (r : K) < 1 - α := by
    rw [div_lt_iff₀ hr_pos]
    have h1 := (div_lt_iff₀ h1α).1 hr_gt
    linarith
  let Hom : Cex1Vertex r → Cex1Vertex r → Type := fun u v ↦ PLift (cex1Adj r u v)
  have instFinHom : ∀ u v, Fintype (Hom u v) := fun u v ↦ by
    dsimp [Hom]
    by_cases h : cex1Adj r u v
    · exact Fintype.ofEquiv Unit ⟨fun _ ↦ ⟨h⟩, fun _ ↦ (), fun _ ↦ rfl, fun _ ↦ rfl⟩
    · exact ⟨∅, fun a ↦ absurd a.down h⟩
  let capFn : Assignment Hom K := fun {u v} _ ↦
    match u, v with
    | .w, .p _ => 10 * (r : K)
    | .p _, .z => 10 * (r : K)
    | .w, .z => 1 / 2
    | .p i, .p j => if i.1 = 0 ∧ j.1 = r then 1 else (r : K)
    | _, _ => 1
  let G : CapacitatedDigraph K (Cex1Vertex r) :=
    { Hom := Hom
      loopless := fun v ↦
        ⟨fun e ↦ lt_irrefl (cex1Layer v) (cex1Layer_lt_of_adj (by omega) e.down)⟩
      cap := capFn
      cap_pos := fun {u v} _ ↦ by
        cases u <;> cases v <;> dsimp [capFn]
        all_goals try split_ifs
        all_goals positivity }
  have hsimp : G.IsSimple := fun u v ↦ ⟨fun a b ↦ by cases a; cases b; rfl⟩
  have hdag : G.IsDAG := fun v hv ↦ by
    have hlt : ∀ {a b : Cex1Vertex r}, G.StrictReachableIn Set.univ a b →
        cex1Layer a < cex1Layer b := by
      intro a b hab
      induction hab with
      | single h => rcases h with ⟨e, -⟩; exact cex1Layer_lt_of_adj (by omega) e.down
      | tail _ h ih =>
        rcases h with ⟨e, -⟩; exact lt_trans ih (cex1Layer_lt_of_adj (by omega) e.down)
    exact lt_irrefl _ (hlt hv)
  -- Key vertices and edges.
  let p0 : Fin (r + 1) := ⟨0, Nat.zero_lt_succ r⟩
  let pr : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
  let eb1 : G.Edge := ⟨.w, .p p0, ⟨rfl⟩⟩
  let eb2 : G.Edge := ⟨.p pr, .z, ⟨rfl⟩⟩
  let ec : G.Edge := ⟨.w, .z, ⟨trivial⟩⟩
  let est : G.Edge := ⟨.p p0, .p pr, ⟨Or.inl ⟨rfl, rfl⟩⟩⟩
  -- Build the `r`-step path `P_e` from `p 0` to `p r`.
  have hbuild_arrows : ∀ (m : ℕ) (hm : m ≤ r) (a : G.Edge),
      a ∈ (cex1BuildPath r m hm).arrows ↔
        ∃ (i : Fin r), i.1 < m ∧
          a = ⟨.p i.castSucc, .p i.succ, ⟨Or.inr rfl⟩⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm a
      simp [cex1BuildPath]
    | succ m ih =>
      intro hm a
      simp only [cex1BuildPath, ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton,
        ih (Nat.le_of_succ_le hm)]
      constructor
      · rintro (⟨i, hi, rfl⟩ | rfl)
        · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
        · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
        · exact Or.inl ⟨i, hlt, rfl⟩
        · right
          have hi_eq : i = ⟨m, hm⟩ := Fin.ext heq
          subst hi_eq; rfl
  let Pe : ArrowWalk G.Hom (.p p0) (.p pr) := cex1BuildPath r r le_rfl
  have hPe_path : Pe.IsPath := G.isPath_of_isDAG hdag Pe
  have hPe_not_est : est ∉ Pe.arrows := by
    intro hmem
    rcases (hbuild_arrows r le_rfl est).1 hmem with ⟨i, -, heq⟩
    have h1 : i.1 = 0 :=
      (congrArg (fun x : G.Edge ↦ match x.1 with | .p k => k.1 | _ => 99) heq).symm
    have h2 : i.1 + 1 = r :=
      (congrArg (fun x : G.Edge ↦ match x.2.1 with | .p k => k.1 | _ => 99) heq).symm
    omega
  -- Alternative 3-edge path `Pc` for commodity `ec`: `w → p 0 → est → p r → z`.
  let Pc : ArrowWalk G.Hom (.w) (.z) :=
    (((ArrowWalk.nil (.w)).cons eb1.2.2).cons est.2.2).cons eb2.2.2
  have hPc_path : Pc.IsPath := G.isPath_of_isDAG hdag Pc
  have hPc_arrows : Pc.arrows = [eb1, est, eb2] := by
    simp [Pc, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, eb1, est, eb2]
  -- Potential function `φ` certifying optimality with `lam = 0`.
  let φ : Cex1Vertex r → K
    | .w => 0
    | .p i => 1 / (10 * (r : K)) + (i.1 : K) / (r : K)
    | .z => 2 / (10 * (r : K)) + 1
  have hφ_le : ∀ a : G.Edge, φ a.2.1 - φ a.1 ≤ (G.ecap a)⁻¹ + 0 := by
    rintro ⟨u, v, h⟩
    rw [add_zero]
    have hadj := h.down
    cases u with
    | w =>
      cases v with
      | w => exact absurd hadj (by simp [cex1Adj])
      | p i =>
        have hi0 : i.1 = 0 := hadj
        simp only [φ, G, CapacitatedDigraph.ecap_mk, capFn]
        rw [hi0]; simp [one_div]
      | z =>
        simp only [φ, G, CapacitatedDigraph.ecap_mk, capFn]
        have h1 : 2 / (10 * (r : K)) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        norm_num; linarith
    | p i =>
      cases v with
      | w => exact absurd hadj (by simp [cex1Adj])
      | p j =>
        dsimp [cex1Adj] at hadj
        simp only [φ, G, CapacitatedDigraph.ecap_mk, capFn]
        rcases hadj with ⟨hi0, hjr⟩ | hsucc
        · simp only [hi0, hjr, and_self, ↓reduceIte, Nat.cast_zero, zero_div, add_zero, inv_one]
          have hrr : (r : K) / (r : K) = 1 := div_self hr_pos.ne'
          linarith
        · have hnot : ¬ (i.1 = 0 ∧ j.1 = r) := fun ⟨h0, hr'⟩ ↦ by omega
          simp only [hnot, ↓reduceIte]
          rw [hsucc, Nat.cast_succ (n := i.1), add_div, ← one_div]
          linarith
      | z =>
        have hir : i.1 = r := hadj
        simp only [φ, G, CapacitatedDigraph.ecap_mk, capFn]
        rw [hir, div_self hr_pos.ne']
        field_simp [hr_pos.ne']; ring_nf; exact le_rfl
    | z => exact absurd hadj (by cases v <;> simp [cex1Adj])
  -- Routing path for every commodity `c`.
  let P_all : ∀ c : G.Edge, ArrowWalk G.Hom c.1 c.2.1 := fun c ↦
    if h1 : c = est then
      @Quiver.Path.cast _ ⟨G.Hom⟩ _ _ _ _
        (congrArg (fun z : G.Edge ↦ z.1) h1.symm)
        (congrArg (fun z : G.Edge ↦ z.2.1) h1.symm) Pe
    else if h2 : c = ec then
      @Quiver.Path.cast _ ⟨G.Hom⟩ _ _ _ _
        (congrArg (fun z : G.Edge ↦ z.1) h2.symm)
        (congrArg (fun z : G.Edge ↦ z.2.1) h2.symm) Pc
    else (ArrowWalk.nil c.1).cons c.2.2
  have hne_est_ec : est ≠ ec := fun h ↦ by
    have := congrArg (fun z : G.Edge ↦ z.1) h
    simp [est, ec] at this
  have hP_est : P_all est = Pe := by simp [P_all]
  have hP_ec : P_all ec = Pc := by simp [P_all, hne_est_ec.symm]
  have hP_other : ∀ c : G.Edge, c ≠ est → c ≠ ec →
      P_all c = (ArrowWalk.nil c.1).cons c.2.2 := fun c h1 h2 ↦ by simp [P_all, h1, h2]
  let f : G.Edge → G.Edge → K := fun c ↦
    G.ofAssignment (walkAssignment (P_all c) (α * G.ecap c))
  let x : G.Edge → K := fun a ↦ (∑ c : G.Edge, f c a) / G.ecap a
  have htight : ∀ a : G.Edge, ∑ c : G.Edge, f c a = x a * G.ecap a := fun a ↦ by
    dsimp [x]; exact (div_mul_cancel₀ _ (G.ecap_pos a).ne').symm
  have hf_nn : ∀ c a : G.Edge, 0 ≤ f c a := fun c a ↦
    walkAssignment_nonneg (P_all c) (mul_nonneg hα0.le (G.ecap_pos c).le) a.1 a.2.1 a.2.2
  have hf_cons : ∀ c : G.Edge, G.FlowConserves c.1 c.2.1 (α * G.ecap c) (f c) := fun c ↦
    G.flowConserves_walkAssignment (P_all c) (α * G.ecap c)
  -- Explicit formula for `∑ c, f c a` by separating `est` and `ec`.
  have hsum_formula : ∀ a : G.Edge,
      ∑ c : G.Edge, f c a = f est a + f ec a +
        (if a = est ∨ a = ec then 0 else α * G.ecap a) := by
    intro a
    rw [← Finset.add_sum_erase Finset.univ (fun c ↦ f c a) (Finset.mem_univ est)]
    have hec_mem : ec ∈ Finset.univ.erase est :=
      Finset.mem_erase.2 ⟨hne_est_ec.symm, Finset.mem_univ ec⟩
    rw [← Finset.add_sum_erase _ (fun c ↦ f c a) hec_mem, ← add_assoc]
    congr 1
    have hcongr : ∑ c ∈ (Finset.univ.erase est).erase ec, f c a =
        ∑ c ∈ (Finset.univ.erase est).erase ec, if c = a then α * G.ecap a else 0 := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have h1 : c ≠ ec := (Finset.mem_erase.1 hc).1
      have h2 : c ≠ est := (Finset.mem_erase.1 (Finset.mem_erase.1 hc).2).1
      dsimp only [f]
      rw [hP_other c h2 h1, CapacitatedDigraph.ofAssignment_apply]
      by_cases hca : c = a
      · subst hca
        have hmem : c ∈ ((ArrowWalk.nil c.1).cons c.2.2).arrows := by
          simp [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil]
        rw [walkAssignment_eq_of_mem (G.isPath_of_isDAG hdag _).nodup_arrows _ hmem]
        simp
      · have hnot : a ∉ ((ArrowWalk.nil c.1).cons c.2.2).arrows := by
          simp [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, Ne.symm hca]
        rw [walkAssignment_eq_zero_of_notMem _ _ hnot]
        simp [hca]
    rw [hcongr, Finset.sum_ite_eq']
    by_cases ha : a = est ∨ a = ec
    · rcases ha with rfl | rfl <;> simp
    · push Not at ha
      have hmem : a ∈ (Finset.univ.erase est).erase ec :=
        Finset.mem_erase.2 ⟨ha.2, Finset.mem_erase.2 ⟨ha.1, Finset.mem_univ a⟩⟩
      simp [ha.1, ha.2, hmem]
  have hf_est_apply : ∀ a : G.Edge, f est a = if a ∈ Pe.arrows then α else 0 := by
    intro a
    dsimp only [f]
    rw [hP_est, CapacitatedDigraph.ofAssignment_apply]
    have hcap_est : G.ecap est = 1 := by simp [G, capFn, est, p0, pr]
    rw [hcap_est, mul_one]
    by_cases ha : a ∈ Pe.arrows
    · rw [walkAssignment_eq_of_mem hPe_path.nodup_arrows α ha]; simp [ha]
    · rw [walkAssignment_eq_zero_of_notMem Pe α ha]; simp [ha]
  have hf_ec_apply : ∀ a : G.Edge,
      f ec a = if a = eb1 ∨ a = est ∨ a = eb2 then α / 2 else 0 := by
    intro a
    dsimp only [f]
    rw [hP_ec, CapacitatedDigraph.ofAssignment_apply]
    have hcap_ec : G.ecap ec = 1 / 2 := rfl
    rw [hcap_ec, mul_one_div]
    by_cases ha : a ∈ Pc.arrows
    · rw [walkAssignment_eq_of_mem hPc_path.nodup_arrows _ ha]
      rw [hPc_arrows, List.mem_cons, List.mem_cons, List.mem_singleton] at ha
      simp [ha]
    · rw [walkAssignment_eq_zero_of_notMem Pc _ ha]
      rw [hPc_arrows, List.mem_cons, List.mem_cons, List.mem_singleton] at ha
      simp [ha]
  -- Evaluate `x a` on every edge `a` and prove `0 ≤ x a < 1` everywhere!
  have hx_lt_one : ∀ a : G.Edge, x a < 1 := by
    intro a
    dsimp only [x]
    rw [div_lt_one (G.ecap_pos a), hsum_formula a, hf_est_apply a, hf_ec_apply a]
    rcases a with ⟨u, v, h⟩
    have hadj := h.down
    cases u with
    | w =>
      cases v with
      | w => exact absurd hadj (by simp [cex1Adj])
      | p i =>
        have hi0 : i = p0 := Fin.ext hadj
        subst hi0
        have hh : h = ⟨rfl⟩ := (hsimp _ _).elim _ _
        subst hh
        have hnotPe : eb1 ∉ Pe.arrows := fun hm ↦ by
          rcases (hbuild_arrows r le_rfl eb1).1 hm with ⟨i, -, h1⟩
          have := congrArg (fun z : G.Edge ↦ z.1) h1
          simp [eb1] at this
        have hne1 : eb1 ≠ est := fun h1 ↦ by
          have := congrArg (fun z : G.Edge ↦ z.1) h1; simp [eb1, est] at this
        have hne2 : eb1 ≠ ec := fun h1 ↦ by
          have := congrArg (fun z : G.Edge ↦ z.2.1) h1; simp [eb1, ec] at this
        have hcap : G.ecap eb1 = 10 * (r : K) := rfl
        change ((if eb1 ∈ Pe.arrows then α else 0) +
          (if eb1 = eb1 ∨ eb1 = est ∨ eb1 = eb2 then α / 2 else 0) +
          (if eb1 = est ∨ eb1 = ec then 0 else α * G.ecap eb1)) < G.ecap eb1
        simp only [hnotPe, ↓reduceIte, true_or, hne1, hne2, or_self, zero_add, hcap]
        have h1 : α < (1 - α) * (r : K) := (div_lt_iff₀ hr_pos).1 hα_div_r_lt
        nlinarith
      | z =>
        have hh : h = ⟨trivial⟩ := (hsimp _ _).elim _ _
        subst hh
        have hnotPe : ec ∉ Pe.arrows := fun hm ↦ by
          rcases (hbuild_arrows r le_rfl ec).1 hm with ⟨i, -, h1⟩
          have := congrArg (fun z : G.Edge ↦ z.1) h1; simp [ec] at this
        have hne_eb1 : ec ≠ eb1 := fun h1 ↦ by
          have := congrArg (fun z : G.Edge ↦ z.2.1) h1; simp [ec, eb1] at this
        have hne_eb2 : ec ≠ eb2 := fun h1 ↦ by
          have := congrArg (fun z : G.Edge ↦ z.1) h1; simp [ec, eb2] at this
        change ((if ec ∈ Pe.arrows then α else 0) +
          (if ec = eb1 ∨ ec = est ∨ ec = eb2 then α / 2 else 0) +
          (if ec = est ∨ ec = ec then 0 else α * G.ecap ec)) < G.ecap ec
        simp only [hnotPe, ↓reduceIte, hne_eb1, hne_est_ec.symm, hne_eb2, or_self, or_true,
          add_zero]
        exact G.ecap_pos ec
    | p i =>
      cases v with
      | w => exact absurd hadj (by simp [cex1Adj])
      | p j =>
        dsimp [cex1Adj] at hadj
        rcases hadj with ⟨hi0, hjr⟩ | hsucc
        · have hi : i = p0 := Fin.ext hi0
          have hj : j = pr := Fin.ext hjr
          subst hi; subst hj
          have hh : h = ⟨Or.inl ⟨rfl, rfl⟩⟩ := (hsimp _ _).elim _ _
          subst hh
          have hcap : G.ecap est = 1 := by simp [G, capFn, est, p0, pr]
          change ((if est ∈ Pe.arrows then α else 0) +
            (if est = eb1 ∨ est = est ∨ est = eb2 then α / 2 else 0) +
            (if est = est ∨ est = ec then 0 else α * G.ecap est)) < G.ecap est
          simp only [hPe_not_est, ↓reduceIte, true_or, or_true, zero_add, add_zero, hcap]
          linarith
        · have hnot : ¬ (i.1 = 0 ∧ j.1 = r) := fun ⟨h0, hr'⟩ ↦ by omega
          have hne_est : (⟨.p i, .p j, h⟩ : G.Edge) ≠ est := fun h1 ↦ by
            have := congrArg (fun z : G.Edge ↦ (z.1, z.2.1)) h1
            simp only [Prod.mk.injEq, Cex1Vertex.p.injEq, est, p0, pr] at this
            exact hnot ⟨congrArg Fin.val this.1, congrArg Fin.val this.2⟩
          have hne_ec : (⟨.p i, .p j, h⟩ : G.Edge) ≠ ec := fun h1 ↦ by
            have := congrArg (fun z : G.Edge ↦ z.1) h1; simp [ec] at this
          have hne_eb1 : (⟨.p i, .p j, h⟩ : G.Edge) ≠ eb1 := fun h1 ↦ by
            have := congrArg (fun z : G.Edge ↦ z.1) h1; simp [eb1] at this
          have hne_eb2 : (⟨.p i, .p j, h⟩ : G.Edge) ≠ eb2 := fun h1 ↦ by
            have := congrArg (fun z : G.Edge ↦ z.2.1) h1; simp [eb2] at this
          have hcap : G.ecap ⟨.p i, .p j, h⟩ = (r : K) := by
            change (if i.1 = 0 ∧ j.1 = r then (1 : K) else (r : K)) = (r : K)
            simp only [hnot, ↓reduceIte]
          simp only [hne_eb1, hne_est, hne_eb2, hne_ec, or_self, ↓reduceIte, add_zero, hcap]
          have h1 : α < (1 - α) * (r : K) := (div_lt_iff₀ hr_pos).1 hα_div_r_lt
          split_ifs <;> nlinarith
      | z =>
        have hir : i = pr := Fin.ext hadj
        subst hir
        have hh : h = ⟨rfl⟩ := (hsimp _ _).elim _ _
        subst hh
        have hnotPe : eb2 ∉ Pe.arrows := fun hm ↦ by
          rcases (hbuild_arrows r le_rfl eb2).1 hm with ⟨i, -, h1⟩
          have := congrArg (fun z : G.Edge ↦ z.2.1) h1; simp [eb2] at this
        have hne1 : eb2 ≠ est := fun h1 ↦ by
          have := congrArg (fun z : G.Edge ↦ z.2.1) h1; simp [eb2, est] at this
        have hne2 : eb2 ≠ ec := fun h1 ↦ by
          have := congrArg (fun z : G.Edge ↦ z.1) h1; simp [eb2, ec] at this
        have hcap : G.ecap eb2 = 10 * (r : K) := rfl
        change ((if eb2 ∈ Pe.arrows then α else 0) +
          (if eb2 = eb1 ∨ eb2 = est ∨ eb2 = eb2 then α / 2 else 0) +
          (if eb2 = est ∨ eb2 = ec then 0 else α * G.ecap eb2)) < G.ecap eb2
        simp only [hnotPe, ↓reduceIte, or_true, hne1, hne2, or_self, zero_add, hcap]
        have h1 : α < (1 - α) * (r : K) := (div_lt_iff₀ hr_pos).1 hα_div_r_lt
        nlinarith
    | z => exact absurd hadj (by cases v <;> simp [cex1Adj])
  have hfeas : G.LPFeasible α (x, f) :=
    ⟨fun a ↦ div_nonneg (Finset.sum_nonneg fun c _ ↦ hf_nn c a) (G.ecap_pos a).le,
     fun a ↦ (hx_lt_one a).le, hf_nn, hf_cons, fun a ↦ le_of_eq (htight a)⟩
  -- Prove `(x, f)` is basic optimal via `isBasicLPOptimal_of_dual_single_path` with `lam = 0`!
  have hbasic : G.IsBasicLPOptimal α (x, f) := by
    refine G.isBasicLPOptimal_of_dual_single_path hα0.le hfeas htight
      (fun _ ↦ 0) (fun c ↦ φ c.2.1 - φ c.1) (fun _ ↦ le_rfl) (fun _ ↦ Or.inl rfl)
      (fun c p _ ↦ G.potential_le_walk_weight hφ_le p) (fun c ↦ ?_)
    refine ⟨P_all c, G.isPath_of_isDAG hdag (P_all c), rfl, ?_⟩
    by_cases h1 : c = est
    · subst h1
      rw [hP_est]
      have hPe_wt : ∀ (m : ℕ) (hm : m ≤ r),
          ((cex1BuildPath r m hm).arrows.map fun a ↦ (G.ecap a)⁻¹ + 0).sum = (m : K) / (r : K) := by
        intro m
        induction m with
        | zero => intro hm; simp [cex1BuildPath]
        | succ m ih =>
          intro hm
          rw [cex1BuildPath, ArrowWalk.arrows_cons, List.map_append, List.sum_append,
            ih (Nat.le_of_succ_le hm), List.map_singleton, List.sum_singleton, add_zero]
          have hnot : ¬ (m = 0 ∧ m + 1 = r) := by omega
          have hcap : G.ecap ⟨.p ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩,
              .p ⟨m + 1, Nat.lt_succ_of_le hm⟩, ⟨Or.inr rfl⟩⟩ = (r : K) := by
            change (if m = 0 ∧ m + 1 = r then (1 : K) else (r : K)) = (r : K)
            simp only [hnot, ↓reduceIte]
          rw [hcap, Nat.cast_succ (n := m), add_div, one_div]
      rw [hPe_wt r le_rfl, div_self hr_pos.ne']
      dsimp [φ, est, p0, pr]
      rw [Nat.cast_zero, zero_div, add_zero, div_self hr_pos.ne']; ring
    · by_cases h2 : c = ec
      · subst h2
        rw [hP_ec, hPc_arrows]
        have hcb1 : G.ecap eb1 = 10 * (r : K) := rfl
        have hcb2 : G.ecap eb2 = 10 * (r : K) := rfl
        have hcst : G.ecap est = 1 := by simp [G, capFn, est, p0, pr]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hcb1, hcb2, hcst, inv_one]
        dsimp [φ, ec]
        field_simp [hr_pos.ne']; ring
      · rw [hP_other c h1 h2, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
          List.map_singleton, List.sum_singleton, add_zero]
        rcases c with ⟨u, v, h⟩
        have hadj := h.down
        cases u with
        | w =>
          cases v with
          | w => exact absurd hadj (by simp [cex1Adj])
          | p i =>
            have hi0 : i.1 = 0 := hadj
            simp only [φ, G, CapacitatedDigraph.ecap_mk, capFn]
            rw [hi0]; simp [one_div]
          | z =>
            have hh : h = ec.2.2 := (hsimp _ _).elim _ _
            subst hh
            exact absurd rfl h2
        | p i =>
          cases v with
          | w => exact absurd hadj (by simp [cex1Adj])
          | p j =>
            dsimp [cex1Adj] at hadj
            rcases hadj with ⟨hi0, hjr⟩ | hsucc
            · have hi : i = p0 := Fin.ext hi0
              have hj : j = pr := Fin.ext hjr
              subst hi; subst hj
              have hh : h = est.2.2 := (hsimp _ _).elim _ _
              subst hh
              exact absurd rfl h1
            · have hnot : ¬ (i.1 = 0 ∧ j.1 = r) := fun ⟨h0, hr'⟩ ↦ by omega
              simp only [φ, G, CapacitatedDigraph.ecap_mk, capFn]
              simp only [hnot, ↓reduceIte]
              rw [hsucc, Nat.cast_succ (n := i.1), add_div, one_div]
              ring
          | z =>
            have hir : i.1 = r := hadj
            simp only [φ, G, CapacitatedDigraph.ecap_mk, capFn]
            rw [hir, div_self hr_pos.ne']
            field_simp [hr_pos.ne']; ring
        | z => exact absurd hadj (by cases v <;> simp [cex1Adj])
  -- Check `x est = α / 2 ∈ (0, α)` and `saturatedEdges x = ∅`.
  have hx_est : x est = α / 2 := by
    have hcap : G.ecap est = 1 := by simp [G, capFn, est, p0, pr]
    dsimp only [x]
    rw [hsum_formula est, hf_est_apply est, hf_ec_apply est, hcap]
    simp [hPe_not_est]
  have hest_low : est ∈ G.lowEdges α x := by
    rw [CapacitatedDigraph.mem_lowEdges, hx_est]
    exact ⟨by linarith, by linarith⟩
  have hsat_empty : G.saturatedEdges x = ∅ := by
    ext a
    simp only [CapacitatedDigraph.mem_saturatedEdges, Finset.notMem_empty, iff_false]
    exact (hx_lt_one a).ne
  have hcard_lt : (G.saturatedEdges x).card < (G.lowEdges α x).card := by
    rw [hsat_empty, Finset.card_empty]
    exact Finset.card_pos.2 ⟨est, hest_low⟩
  refine ⟨Cex1Vertex r, inferInstance, inferInstance, G, instFinHom, (x, f), est, Pe,
    hsimp, hdag, hbasic, hcard_lt, hest_low, hPe_path, hPe_not_est, ?_, ?_⟩
  · intro a ha; dsimp only; rw [hf_est_apply a]; simp [ha, hα0]
  · intro a _; exact (hx_lt_one a).ne


end Papers.arxiv_2504_16744
