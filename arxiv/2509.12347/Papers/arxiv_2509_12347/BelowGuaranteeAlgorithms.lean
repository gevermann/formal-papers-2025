module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Tomohiro Koana, "Graph
   Coloring Below Guarantees via Co-Triangle Packing", arXiv:2509.12347,
   https://arxiv.org/abs/2509.12347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.FineGrained.Randomized
public import CslibFrontier.Computability.Complexity.Problems.ChromaticNumber
public import Papers.arxiv_2509_12347.GraphGuarantees
public import Papers.arxiv_2509_12347.GreedyPacking
public import Papers.arxiv_2509_12347.Hardness
public import Papers.arxiv_2509_12347.ModulatorAlgorithm

import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Below-Guarantee Coloring Algorithms (`thm:dualcolor` & `thm:guarantee`)

This module formalizes the two headline algorithmic theorems of Shyan Akmal and Tomohiro Koana,
"Graph Coloring Below Guarantees via Co-Triangle Packing" (`arXiv:2509.12347`), Section 5
(`main.tex:757-880`):

* **`thm_dualcolor` (`thm:dualcolor`, `main.tex:201-204`, `main.tex:757-777`)**:
  `(n - k)`-Coloring (`DualColoring`) is solvable in randomized one-sided `RP` time
  `O*(2 ^ (3 / 2 * k))` (zero false positives, false-negative error at most `1 / 3`), via greedy
  maximal co-triangle (`K₃ᶜ`) packing in `Gᶜ` combined with `lemma_main`.
* **`thm_guarantee` (`thm:guarantee`, `main.tex:249-253`, `main.tex:782-879`)**:
  `ChromaticNumber` parameterized below the structural guarantee `ω(G) + μ(Gᶜ)`
  (`guaranteeParam (G, c) = ω(G) + μ(Gᶜ) - c`) is solvable in randomized one-sided `RP` time
  `O*(2 ^ (6 * k))`, via greedy maximal co-triangle packing, polynomial-time maximum matching on
  residual graphs (`Cslib.Complexity.Graph.computableInPolyTime_maximumMatching`), `claim_ineq`,
  and `lemma_main` — requiring no oracle for `ω(G)` or `k`.
* **`thm_guarantee_below`**: explicit promise corollary for instances `(G, c, k)` with `1 ≤ k`
  and `c = ω(G) + μ(Gᶜ) - k`, parameterized directly by `k`.
* **`thm_dualcolor_ptm`, `thm_guarantee_ptm`**: native fair-coin `MultiTapePTM` compilations of
  both algorithms.
-/

public section

namespace Papers.arxiv_2509_12347

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM ComputableInPolyTime SimpleGraph

/-! ### 1. Real-Factor Promise Reduction Transfer -/

/-- Transfer of `SolvesWithErrorInExpTime` along a polynomial-time promise reduction with a
nonnegative real linear parameter factor `c ≥ 0` (used for `c = 3 / 2` in `thm:dualcolor`). -/
theorem solvesWithErrorInExpTime_of_promiseReduction_real
    {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {X : PromiseProblem α} {Y : PromiseProblem β}
    {E : ErrorModel} {μA : α → ℕ} {μB : β → ℕ} {r : α → β}
    (hr : ComputableInPolyTime r enc encB)
    (hyes : ∀ a ∈ X.yes, r a ∈ Y.yes) (hno : ∀ a ∈ X.no, r a ∈ Y.no)
    {c : ℝ} (hc : 0 ≤ c) (hμ : ∀ a, (μB (r a) : ℝ) ≤ c * μA a + c)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hY : SolvesWithErrorInExpTime Y encB E μB δ) :
    SolvesWithErrorInExpTime X enc E μA (c * δ) := by
  obtain ⟨e, ℓ, V, Tℓ, Sℓ, Tv, Sv, k, hℓ, hV, ht, hYyes, hYno⟩ := hY
  obtain ⟨d, _, hr'⟩ := hr.exists_degree
  obtain ⟨l, hl⟩ := hr'.inO.length_le_time
  have hℓ' := hℓ.comp hr'.inO
  have hpair := (hr'.inO.comp (ComputableInO.fst enc encBits)).prod (ComputableInO.snd enc encBits)
  have hV' := hV.comp hpair
  obtain ⟨cℓ, hlen_ℓ⟩ := hℓ.length_le_time
  set D : ℕ := max d 1
  let K_real : ℝ := (12 + 4 * cℓ) * (k * 2 ^ (δ * c) * (2 * l + 1) ^ e + k + 1)
  refine ⟨D * (e + 1), ℓ ∘ r, fun p => V (r p.1, p.2), _, _, _, _, ⌈K_real⌉₊,
    hℓ', hV', fun a w hw => ?_, fun a ha => hYyes (r a) (hyes a ha),
    fun a ha => hYno (r a) (hno a ha)⟩
  set P : ℝ := (((enc a).length : ℝ) + 1) ^ D
  set Xr : ℝ := (2 : ℝ) ^ (c * δ * μA a)
  have hL1 : (1 : ℝ) ≤ ((enc a).length : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hP : 1 ≤ P := one_le_pow₀ hL1
  have hPd : (((enc a).length : ℝ) + 1) ^ d ≤ P := pow_le_pow_right₀ hL1 (le_max_left d 1)
  have hLP : ((enc a).length : ℝ) + 1 ≤ P :=
    le_self_pow₀ hL1 (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_right d 1)))
  have hX : 1 ≤ Xr := Real.one_le_rpow (by norm_num) (by positivity)
  have hn1 : ((encB (r a)).length : ℝ) + 1 ≤ (2 * l + 1) * P := by
    have hn0 : ((encB (r a)).length : ℝ) ≤ l * (P + 1) := by
      have h1 : l * ((((enc a).length : ℝ) + 1) ^ d + 1) ≤ l * (P + 1) := by gcongr
      exact (by exact_mod_cast hl a : ((encB (r a)).length : ℝ) ≤ _).trans h1
    have h2 : (l : ℝ) * (P + 1) ≤ l * (2 * P) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  have hpow : (((encB (r a)).length : ℝ) + 1) ^ e ≤ (2 * l + 1) ^ e * P ^ e := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hn1 e
  set U : ℝ := k * 2 ^ (δ * c) * (2 * l + 1) ^ e + k + 1
  set Z : ℝ := U * (Xr * P ^ (e + 1))
  have hU1 : 1 ≤ U := by
    dsimp only [U]
    linarith [show (0 : ℝ) ≤ k * 2 ^ (δ * c) * (2 * l + 1) ^ e + k by positivity]
  have hXP_le : Xr * P ^ e ≤ Xr * P ^ (e + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP (Nat.le_add_right e 1)) (by positivity)
  have hPZ : P ≤ Z :=
    ((le_self_pow₀ hP (Nat.succ_ne_zero e)).trans (le_mul_of_one_le_left (by positivity) hX)).trans
      (le_mul_of_one_le_left (by positivity) hU1)
  have hexp : (2 : ℝ) ^ (δ * μB (r a)) ≤ 2 ^ (δ * c) * Xr := by
    have hle : δ * (μB (r a) : ℝ) ≤ δ * c + c * δ * μA a := by
      have h1 := mul_le_mul_of_nonneg_left (hμ a) hδ
      linarith
    calc (2 : ℝ) ^ (δ * μB (r a))
        ≤ (2 : ℝ) ^ (δ * c + c * δ * μA a) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      _ = 2 ^ (δ * c) * Xr := Real.rpow_add (by norm_num) _ _
  have htra_base : ((encB (r a)).length + Tℓ (r a) + Tv (r a, w) : ℝ) + 1 ≤ U * (Xr * P ^ e) := by
    have htra := ht (r a) w hw
    have hmul : (k : ℝ) * (2 ^ (δ * μB (r a)) * (((encB (r a)).length : ℝ) + 1) ^ e) ≤
        (k * 2 ^ (δ * c) * (2 * l + 1) ^ e) * (Xr * P ^ e) := by
      have hm0 := mul_le_mul_of_nonneg_left (mul_le_mul hexp hpow (by positivity) (by positivity))
        (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      linarith [show (k : ℝ) * (2 ^ (δ * c) * Xr * ((2 * l + 1) ^ e * P ^ e)) =
        (k * 2 ^ (δ * c) * (2 * l + 1) ^ e) * (Xr * P ^ e) by ring]
    have h1_le : (1 : ℝ) ≤ Xr * P ^ e := one_le_mul_of_one_le_of_one_le hX (one_le_pow₀ hP)
    have hk1 : (k : ℝ) ≤ k * (Xr * P ^ e) := le_mul_of_one_le_right (Nat.cast_nonneg k) h1_le
    dsimp only [U, Xr] at htra hmul ⊢
    linarith
  have hY_bound : ((encB (r a)).length + Tℓ (r a) + Tv (r a, w) : ℝ) + 1 ≤ Z :=
    htra_base.trans (mul_le_mul_of_nonneg_left hXP_le (by positivity))
  have hℓ_le : (ℓ (r a) : ℝ) ≤ cℓ * Z := by
    have h1 := hlen_ℓ (r a)
    rw [encUnary_apply, List.length_replicate] at h1
    have hTℓ_le : (Tℓ (r a) : ℝ) + 1 ≤ Z := by
      linarith [(Nat.cast_nonneg (encB (r a)).length : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (Tv (r a, w)) : (0 : ℝ) ≤ _)]
    exact (by exact_mod_cast h1 : (ℓ (r a) : ℝ) ≤ cℓ * ((Tℓ (r a) : ℝ) + 1)).trans
      (mul_le_mul_of_nonneg_left hTℓ_le (Nat.cast_nonneg cℓ))
  have hpair_le : ((encPair enc encBits (a, w)).length : ℝ) ≤ 2 * Z + cℓ * Z := by
    dsimp only [Function.comp_apply] at hw
    simp only [length_encPair, encBits, Function.Embedding.refl_apply, hw]
    push_cast
    linarith
  have htot : ((enc a).length : ℝ) + ((((enc a).length : ℝ) + 1) ^ d + Tℓ (r a)) +
      (((((encPair enc encBits (a, w)).length : ℝ) + (((enc a).length : ℝ) + 1) ^ d) +
        (encPair enc encBits (a, w)).length) + Tv (r a, w)) ≤
      K_real * (Xr * P ^ (e + 1)) := by
    have hZ_nn : 0 ≤ Z := by positivity
    have hcℓ_Z : 0 ≤ (cℓ : ℝ) * Z := by positivity
    rw [show K_real * (Xr * P ^ (e + 1)) = 12 * Z + 4 * ((cℓ : ℝ) * Z) by
      dsimp only [K_real, Z]; ring]
    linarith [(Nat.cast_nonneg (encB (r a)).length : (0 : ℝ) ≤ _)]
  have hceil : K_real * (Xr * P ^ (e + 1)) ≤ ⌈K_real⌉₊ * (Xr * P ^ (e + 1)) + ⌈K_real⌉₊ := by
    have h1 := mul_le_mul_of_nonneg_right (Nat.le_ceil K_real)
      (by positivity : (0 : ℝ) ≤ Xr * P ^ (e + 1))
    linarith [(Nat.cast_nonneg ⌈K_real⌉₊ : (0 : ℝ) ≤ _)]
  dsimp only [Function.comp_apply]
  push_cast
  rw [pow_mul]
  dsimp only [P, Xr] at htot hceil
  exact htot.trans hceil

private lemma card_vertices_eq_distinctVertices (G : Graph) :
    Fintype.card {v // v ∈ G.vertices} = G.distinctVertices.length := by
  have heq : (Finset.univ : Finset {v // v ∈ G.vertices}).card =
      G.distinctVertices.toFinset.card := by
    refine Finset.card_bij (fun v _ => v.1) (fun v _ => List.mem_toFinset.mpr
      (Graph.mem_distinctVertices.mpr v.2)) (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ?_)
    exact ⟨⟨x, Graph.mem_distinctVertices.mp (List.mem_toFinset.mp hx)⟩, Finset.mem_univ _, rfl⟩
  rw [Finset.card_univ, List.toFinset_card_of_nodup G.nodup_distinctVertices] at heq
  exact heq

private lemma trivialYesMod_mem :
    (⟨⟨[], []⟩, 0, []⟩ : ModulatorInstance) ∈ CoK3FreeModulatorColoring.yes := by
  refine ⟨?_, ?_⟩
  · intro C hC
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hC.card_eq]; omega)
    exact (List.not_mem_nil v.1.2).elim
  · exact ⟨SimpleGraph.Coloring.mk (fun v => (List.not_mem_nil v.2).elim)
      (fun {v} => (List.not_mem_nil v.2).elim)⟩

private lemma greedyModulator_isCoK3Free (G : Graph) :
    IsCoK3FreeModulator G.induced
      {v : {x // x ∈ G.vertices} | v.1 ∈ flatTriVerts (greedyTrianglePacking G.compl)} := by
  have hmax := (greedyTrianglePacking_maximal G.compl).2
  have hcomp : (G.compl.induced : SimpleGraph {v // v ∈ G.vertices}) = G.inducedᶜ :=
    Graph.induced_compl G
  change (G.inducedᶜ.induce
    {v : {x // x ∈ G.vertices} | v.1 ∈ flatTriVerts (greedyTrianglePacking G.compl)}ᶜ).CliqueFree 3
  rw [← hcomp]
  exact hmax

/-! ### 2. Theorem `thm:dualcolor`: `(n - k)`-Coloring in `O*(2 ^ (3k / 2))` Time -/

/-- **`(n - k)`-Coloring (Dual Coloring)** (`thm:dualcolor`, `main.tex:190-204`):
instances `(G, k)` where `G` admits a proper coloring using at most `|V(G)| - k` colors. -/
@[expose] def DualColoring : Set DualParamInstance :=
  {x | x.graph.induced.Colorable (x.graph.distinctVertices.length - x.param)}

lemma mem_DualColoring_iff (x : DualParamInstance) :
    x ∈ DualColoring ↔ x.graph.induced.Colorable (x.graph.distinctVertices.length - x.param) :=
  Iff.rfl

/-- Polynomial-time reduction from `DualColoring` to `CoK3FreeModulatorColoring`: compute a greedy
maximal triangle packing `T` in `Gᶜ`; if `2 * |T| ≥ k`, output a trivial YES instance; otherwise
output `(G, n - k, flatTriVerts T)` with modulator size `3 * |T| < 3k / 2`. -/
def dualColorToModulator (x : DualParamInstance) : ModulatorInstance :=
  let T := greedyTrianglePacking x.graph.compl
  if decide (x.param ≤ 2 * T.length) then ⟨⟨[], []⟩, 0, []⟩
  else ⟨x.graph, x.graph.distinctVertices.length - x.param, flatTriVerts T⟩

private theorem computableInPolyTime_dualColorToModulator :
    ComputableInPolyTime dualColorToModulator encDualParam encModulatorInstance := by
  unfold dualColorToModulator
  have hG : ComputableInPolyTime (fun x : DualParamInstance => x.graph)
      encDualParam encGraph := encDualParam_graph_polyTime ComputableInPolyTime.id'
  have hk : ComputableInPolyTime (fun x : DualParamInstance => x.param)
      encDualParam encNat := encDualParam_param_polyTime ComputableInPolyTime.id'
  have hT : ComputableInPolyTime (fun x : DualParamInstance => greedyTrianglePacking x.graph.compl)
      encDualParam (encList encTri) := by
    simpa only [Function.comp_def] using
      computableInPolyTime_greedyTrianglePacking.comp (Graph.computableInPolyTime_compl.comp hG)
  have ht_bin : ComputableInPolyTime
      (fun x : DualParamInstance => (greedyTrianglePacking x.graph.compl).length)
      encDualParam encNat := by
    simpa only [Function.comp_def] using
      ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.length_list encTri).comp hT)
  have h2t : ComputableInPolyTime
      (fun x : DualParamInstance => 2 * (greedyTrianglePacking x.graph.compl).length)
      encDualParam encNat :=
    ComputableInPolyTime.binary_mul' (const 2) ht_bin
  have hcond : ComputableInPolyTime
      (fun x : DualParamInstance =>
        decide (x.param ≤ 2 * (greedyTrianglePacking x.graph.compl).length))
      encDualParam encBool :=
    ComputableInPolyTime.binary_le' hk h2t
  have hn_bin : ComputableInPolyTime
      (fun x : DualParamInstance => x.graph.distinctVertices.length)
      encDualParam encNat := by
    simpa only [Function.comp_def] using
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encNat).comp
          (Graph.computableInPolyTime_distinctVertices.comp hG))
  have hcol : ComputableInPolyTime
      (fun x : DualParamInstance => x.graph.distinctVertices.length - x.param)
      encDualParam encNat :=
    ComputableInPolyTime.binary_sub' hn_bin hk
  have hS : ComputableInPolyTime
      (fun x : DualParamInstance => flatTriVerts (greedyTrianglePacking x.graph.compl))
      encDualParam (encList encNat) := by
    simpa only [Function.comp_def] using computableInPolyTime_flatTriVerts.comp hT
  exact ComputableInPolyTime.ite' hcond (const (encOut := encModulatorInstance) ⟨⟨[], []⟩, 0, []⟩)
    (encModulatorInstance_mk_polyTime hG hcol hS)

/-- **Theorem (`thm:dualcolor`, `main.tex:201-204`, `main.tex:757-777`)**:
`(n - k)`-Coloring (`DualColoring`) can be solved in one-sided `RP` randomized time
`O*(2 ^ (3k / 2))` (zero false positives and false-negative probability at most `1 / 3`). -/
theorem thm_dualcolor :
    SolvesWithErrorInExpTime (PromiseProblem.ofSet DualColoring) encDualParam
      (ErrorModel.oneSidedRP (1 / 3) (by norm_num) (by norm_num))
      DualParamInstance.param (3 / 2) := by
  have h := solvesWithErrorInExpTime_of_promiseReduction_real
    (X := PromiseProblem.ofSet DualColoring) (Y := CoK3FreeModulatorColoring)
    (μA := DualParamInstance.param) (μB := fun y => y.modulator.length)
    (r := dualColorToModulator) computableInPolyTime_dualColorToModulator
    (fun x hx => ?_) (fun x hx => ?_) (c := 3 / 2) (by norm_num) (fun x => ?_)
    (by norm_num) lemma_main
  · simpa only [mul_one] using h
  · unfold dualColorToModulator
    by_cases hle : x.param ≤ 2 * (greedyTrianglePacking x.graph.compl).length
    · rw [ite_eq_left (decide_eq_true hle)]
      exact trivialYesMod_mem
    · rw [ite_eq_right (by simp [hle])]
      exact ⟨greedyModulator_isCoK3Free x.graph, hx⟩
  · unfold dualColorToModulator
    by_cases hle : x.param ≤ 2 * (greedyTrianglePacking x.graph.compl).length
    · exfalso
      have htake := greedyTrianglePacking_take_spec x.graph.compl le_rfl
      rw [List.take_length] at htake
      have hcov : IsCliqueCoverable x.graph.compl.induced
          (Fintype.card {v // v ∈ x.graph.compl.vertices} -
            2 * (greedyTrianglePacking x.graph.compl).length) := by
        simpa only [htake.2.1] using isCliqueCoverable_of_trianglePacking htake.1
      have hcomp : (x.graph.compl.induced : SimpleGraph {v // v ∈ x.graph.vertices}) =
          x.graph.inducedᶜ := Graph.induced_compl x.graph
      have hcard : Fintype.card {v // v ∈ x.graph.compl.vertices} =
          x.graph.distinctVertices.length := card_vertices_eq_distinctVertices x.graph
      rw [hcard] at hcov
      have hcov' : IsCliqueCoverable x.graph.inducedᶜ
          (x.graph.distinctVertices.length - x.param) := by
        have hmono := hcov.mono (Nat.sub_le_sub_left hle x.graph.distinctVertices.length)
        exact hcomp ▸ hmono
      exact hx ((colorable_iff_compl_isCliqueCoverable _ _).mpr hcov')
    · rw [ite_eq_right (by simp [hle])]
      exact ⟨greedyModulator_isCoK3Free x.graph, hx⟩
  · unfold dualColorToModulator
    by_cases hle : x.param ≤ 2 * (greedyTrianglePacking x.graph.compl).length
    · rw [ite_eq_left (decide_eq_true hle)]
      simp only [List.length_nil, Nat.cast_zero]
      positivity
    · rw [ite_eq_right (by simp [hle])]
      dsimp only
      rw [length_flatTriVerts]
      have hlt : 2 * (greedyTrianglePacking x.graph.compl).length < x.param := Nat.lt_of_not_ge hle
      have h3 : (3 * (greedyTrianglePacking x.graph.compl).length : ℝ) ≤
          (3 / 2 : ℝ) * x.param := by
        have hlt_r : (2 : ℝ) * (greedyTrianglePacking x.graph.compl).length < x.param := by
          exact_mod_cast hlt
        linarith
      push_cast
      linarith

/-- Native fair-coin `MultiTapePTM` compilation of `thm_dualcolor` (`thm:dualcolor`,
`main.tex:201-204`). -/
theorem thm_dualcolor_ptm :
    ∃ (e c : ℕ) (clock : DualParamInstance → ℕ) (k : ℕ) (State : Type) (_ : Finite State)
      (machine : MultiTapePTM k Bool State),
      (∀ x, (clock x : ℝ) ≤ c * (2 ^ ((3 / 2 : ℝ) * x.param) *
        ((encDualParam x).length + 1) ^ e) + c) ∧
      (∀ x, ∀ final ∈ (ProbComp.eval
          (machine.runClosedConfigFrom (clock x)
            (machine.initialConfig (encDualParam x)))).support,
          final.tapes.state = none) ∧
      (∀ x ∈ DualColoring,
        2 / 3 ≤ ((ProbComp.eval (machine.runClosed (clock x) (encDualParam x))) [true]).toReal ∧
        ((ProbComp.eval (machine.runClosed (clock x) (encDualParam x))) [false]).toReal ≤ 1 / 3) ∧
      ∀ x ∉ DualColoring,
        ((ProbComp.eval (machine.runClosed (clock x) (encDualParam x))) [true]).toReal ≤ 0 := by
  obtain ⟨e, he⟩ := thm_dualcolor
  obtain ⟨c, clock, k, State, hfin, machine, hclk, hhalt, hyes, hno⟩ :=
    exists_ptm_of_solvesWithErrorInTimeO (fun _ => by positivity) he
  refine ⟨e, c, clock, k, State, hfin, machine, hclk, hhalt, fun x hx => ?_, fun x hx => ?_⟩
  · have h := hyes x hx; dsimp only [ErrorModel.oneSidedRP] at h; constructor <;> linarith
  · simpa [ErrorModel.oneSidedRP] using hno x hx

/-! ### 3. Theorem `thm:guarantee`: Coloring Below `ω(G) + μ(Gᶜ)` in `O*(2 ^ (6k))` Time -/

/-- The structural below-guarantee parameter `ω(G) + μ(Gᶜ) - c` of a `ChromaticNumberInstance`
(`obs:structure-guarantee`, `thm:guarantee`, `main.tex:224-253`). -/
noncomputable def guaranteeParam (x : ChromaticNumberInstance) : ℕ :=
  x.graph.induced.cliqueNum + matchingNum x.graph.inducedᶜ - x.colors

/-- Size of the clique cover of `Gbar` obtained from the first `s` triangles of `T` together with
a maximum matching on `Gbar \ V(T.take s)` and remaining unmatched singletons:
`|V(Gbar)| - 2 * s - μ(Gbar \ V(T.take s))`. -/
def guaranteePrefixCover (Gbar : Graph) (T : List (ℕ × ℕ × ℕ)) (s : ℕ) : ℕ :=
  Gbar.distinctVertices.length - 2 * s -
    (deleteVertices Gbar (flatTriVerts (T.take s))).maximumMatching.length

/-- Zero-oracle prefix scan over `s ∈ {0, ..., T.length}` testing whether the `s`-triangle plus
residual-matching clique cover already uses at most `x.colors` cliques. -/
def hasSmallPrefixCover (x : ChromaticNumberInstance) (Gbar : Graph)
    (T : List (ℕ × ℕ × ℕ)) : Bool :=
  (List.range (T.length + 1)).any fun s => decide (guaranteePrefixCover Gbar T s ≤ x.colors)

/-- Polynomial-time reduction from below-guarantee `ChromaticNumber` to `CoK3FreeModulatorColoring`:
compute `T := greedyTrianglePacking Gᶜ`; if any prefix `s ∈ {0, ..., |T|}` together with a maximum
matching in `Gᶜ \ V(T.take s)` certifies a `c`-coloring, output a trivial YES instance; otherwise
output `(G, c, flatTriVerts T)`, whose modulator size is strictly less than `6 * (ω + μ̄ - c)`. -/
def guaranteeToModulator (x : ChromaticNumberInstance) : ModulatorInstance :=
  let Gbar := x.graph.compl
  let T := greedyTrianglePacking Gbar
  if hasSmallPrefixCover x Gbar T then ⟨⟨[], []⟩, 0, []⟩
  else ⟨x.graph, x.colors, flatTriVerts T⟩

private theorem computableInPolyTime_guaranteePrefixCover :
    ComputableInPolyTime
      (fun p : (Graph × List (ℕ × ℕ × ℕ)) × ℕ => guaranteePrefixCover p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encTri)) encUnary) encNat := by
  unfold guaranteePrefixCover
  have hG : ComputableInPolyTime (fun p : (Graph × List (ℕ × ℕ × ℕ)) × ℕ => p.1.1)
      (encPair (encPair encGraph (encList encTri)) encUnary) encGraph := fst' (fst _ _)
  have hT : ComputableInPolyTime (fun p : (Graph × List (ℕ × ℕ × ℕ)) × ℕ => p.1.2)
      (encPair (encPair encGraph (encList encTri)) encUnary) (encList encTri) := snd' (fst _ _)
  have hdv : ComputableInPolyTime
      (fun p : (Graph × List (ℕ × ℕ × ℕ)) × ℕ => p.1.1.distinctVertices)
      (encPair (encPair encGraph (encList encTri)) encUnary) (encList encNat) := by
    simpa only [Function.comp_def] using Graph.computableInPolyTime_distinctVertices.comp hG
  have hn : ComputableInPolyTime
      (fun p : (Graph × List (ℕ × ℕ × ℕ)) × ℕ => p.1.1.distinctVertices.length)
      (encPair (encPair encGraph (encList encTri)) encUnary) encUnary := by
    simpa only [Function.comp_def] using (ComputableInPolyTime.length_list encNat).comp hdv
  have hs : ComputableInPolyTime (fun p : (Graph × List (ℕ × ℕ × ℕ)) × ℕ => p.2)
      (encPair (encPair encGraph (encList encTri)) encUnary) encUnary := snd _ _
  have h2s : ComputableInPolyTime (fun p : (Graph × List (ℕ × ℕ × ℕ)) × ℕ => 2 * p.2)
      (encPair (encPair encGraph (encList encTri)) encUnary) encUnary :=
    ComputableInPolyTime.unary_mul' (const 2) hs
  have htake : ComputableInPolyTime (fun p : (Graph × List (ℕ × ℕ × ℕ)) × ℕ => p.1.2.take p.2)
      (encPair (encPair encGraph (encList encTri)) encUnary) (encList encTri) :=
    listTakeWithInput hT hs
  have hflat : ComputableInPolyTime
      (fun p : (Graph × List (ℕ × ℕ × ℕ)) × ℕ => flatTriVerts (p.1.2.take p.2))
      (encPair (encPair encGraph (encList encTri)) encUnary) (encList encNat) := by
    simpa only [Function.comp_def] using computableInPolyTime_flatTriVerts.comp htake
  have hdel : ComputableInPolyTime
      (fun p : (Graph × List (ℕ × ℕ × ℕ)) × ℕ =>
        deleteVertices p.1.1 (flatTriVerts (p.1.2.take p.2)))
      (encPair (encPair encGraph (encList encTri)) encUnary) encGraph := by
    simpa only [Function.comp_def] using computableInPolyTime_deleteVertices.comp (hG.prod hflat)
  have hmatch : ComputableInPolyTime
      (fun p : (Graph × List (ℕ × ℕ × ℕ)) × ℕ =>
        (deleteVertices p.1.1 (flatTriVerts (p.1.2.take p.2))).maximumMatching)
      (encPair (encPair encGraph (encList encTri)) encUnary) (encList (encPair encNat encNat)) := by
    simpa only [Function.comp_def] using Graph.computableInPolyTime_maximumMatching.comp hdel
  have hμ : ComputableInPolyTime
      (fun p : (Graph × List (ℕ × ℕ × ℕ)) × ℕ =>
        (deleteVertices p.1.1 (flatTriVerts (p.1.2.take p.2))).maximumMatching.length)
      (encPair (encPair encGraph (encList encTri)) encUnary) encUnary := by
    simpa only [Function.comp_def] using
      (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hmatch
  have hdiff : ComputableInPolyTime
      (fun p : (Graph × List (ℕ × ℕ × ℕ)) × ℕ =>
        p.1.1.distinctVertices.length - 2 * p.2 -
          (deleteVertices p.1.1 (flatTriVerts (p.1.2.take p.2))).maximumMatching.length)
      (encPair (encPair encGraph (encList encTri)) encUnary) encUnary :=
    ComputableInPolyTime.unary_sub' (ComputableInPolyTime.unary_sub' hn h2s) hμ
  simpa only [Function.comp_def] using ComputableInPolyTime.unary_to_binary.comp hdiff

private theorem computableInPolyTime_guaranteeToModulator :
    ComputableInPolyTime guaranteeToModulator encChromaticNumber encModulatorInstance := by
  unfold guaranteeToModulator
  have hG : ComputableInPolyTime (fun x : ChromaticNumberInstance => x.graph)
      encChromaticNumber encGraph := by fun_prop
  have hc : ComputableInPolyTime (fun x : ChromaticNumberInstance => x.colors)
      encChromaticNumber encNat := by fun_prop
  have hGbar : ComputableInPolyTime (fun x : ChromaticNumberInstance => x.graph.compl)
      encChromaticNumber encGraph := by
    simpa only [Function.comp_def] using Graph.computableInPolyTime_compl.comp hG
  have hT : ComputableInPolyTime
      (fun x : ChromaticNumberInstance => greedyTrianglePacking x.graph.compl)
      encChromaticNumber (encList encTri) := by
    simpa only [Function.comp_def] using computableInPolyTime_greedyTrianglePacking.comp hGbar
  have hTlen : ComputableInPolyTime
      (fun x : ChromaticNumberInstance => (greedyTrianglePacking x.graph.compl).length)
      encChromaticNumber encUnary := by
    simpa only [Function.comp_def] using (ComputableInPolyTime.length_list encTri).comp hT
  have hrng : ComputableInPolyTime
      (fun x : ChromaticNumberInstance =>
        List.range ((greedyTrianglePacking x.graph.compl).length + 1))
      encChromaticNumber (encList encUnary) := by
    simpa only [Function.comp_def] using
      ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_add' hTlen (const 1))
  have hscan : ComputableInPolyTime
      (fun x : ChromaticNumberInstance =>
        hasSmallPrefixCover x x.graph.compl (greedyTrianglePacking x.graph.compl))
      encChromaticNumber encBool := by
    unfold hasSmallPrefixCover
    apply anyWithInput hrng
    have hGb1 : ComputableInPolyTime
        (fun p : ChromaticNumberInstance × ℕ => p.1.graph.compl)
        (encPair encChromaticNumber encUnary) encGraph := by
      simpa only [Function.comp_def] using hGbar.comp (fst _ _)
    have hT1 : ComputableInPolyTime
        (fun p : ChromaticNumberInstance × ℕ => greedyTrianglePacking p.1.graph.compl)
        (encPair encChromaticNumber encUnary) (encList encTri) := by
      simpa only [Function.comp_def] using hT.comp (fst _ _)
    have hc1 : ComputableInPolyTime
        (fun p : ChromaticNumberInstance × ℕ => p.1.colors)
        (encPair encChromaticNumber encUnary) encNat := by
      simpa only [Function.comp_def] using hc.comp (fst _ _)
    have hcov : ComputableInPolyTime
        (fun p : ChromaticNumberInstance × ℕ =>
          guaranteePrefixCover p.1.graph.compl (greedyTrianglePacking p.1.graph.compl) p.2)
        (encPair encChromaticNumber encUnary) encNat := by
      simpa only [Function.comp_def] using
        computableInPolyTime_guaranteePrefixCover.comp ((hGb1.prod hT1).prod (snd _ _))
    exact ComputableInPolyTime.binary_le' hcov hc1
  have hS : ComputableInPolyTime
      (fun x : ChromaticNumberInstance => flatTriVerts (greedyTrianglePacking x.graph.compl))
      encChromaticNumber (encList encNat) := by
    simpa only [Function.comp_def] using computableInPolyTime_flatTriVerts.comp hT
  exact ComputableInPolyTime.ite' hscan
    (const (encOut := encModulatorInstance) ⟨⟨[], []⟩, 0, []⟩)
    (encModulatorInstance_mk_polyTime hG hc hS)

private lemma colorable_of_prefixCover_le {G : Graph} {c s : ℕ}
    (hs : s ≤ (greedyTrianglePacking G.compl).length)
    (hle : guaranteePrefixCover G.compl (greedyTrianglePacking G.compl) s ≤ c) :
    G.induced.Colorable c := by
  have htake := greedyTrianglePacking_take_spec G.compl hs
  set T_s := (greedyTrianglePacking G.compl).take s
  set P := triListToFinset G.compl T_s
  set S_fin : Finset {v // v ∈ G.compl.vertices} := P.biUnion id
  have hS_set : (S_fin : Set {v // v ∈ G.compl.vertices})ᶜ =
      {v : {x // x ∈ G.compl.vertices} | v.1 ∉ flatTriVerts T_s} := by
    dsimp only [S_fin, P]
    rw [htake.2.2]
    ext v
    simp [mem_modFinset_iff]
  have hμ : (deleteVertices G.compl (flatTriVerts T_s)).maximumMatching.length =
      matchingNum (G.compl.induced.induce (S_fin : Set {v // v ∈ G.compl.vertices})ᶜ) := by
    rw [length_maximumMatching_deleteVertices, hS_set]
  obtain ⟨f, g, hf, hg, hfg, hadj⟩ :=
    exists_max_matching_pairs (G.compl.induced.induce (S_fin : Set {v // v ∈ G.compl.vertices})ᶜ)
  have hcov : IsCliqueCoverable G.compl.induced
      (Fintype.card {v // v ∈ G.compl.vertices} - 2 * P.card -
        matchingNum (G.compl.induced.induce (S_fin : Set {v // v ∈ G.compl.vertices})ᶜ)) :=
    isCliqueCoverable_of_trianglePacking_and_matching htake.1 hf hg hfg hadj
  have hcard : Fintype.card {v // v ∈ G.compl.vertices} = G.compl.distinctVertices.length :=
    card_vertices_eq_distinctVertices G.compl
  rw [hcard, htake.2.1, ← hμ] at hcov
  have hcov_c : IsCliqueCoverable G.compl.induced c := hcov.mono hle
  have hcomp : (G.compl.induced : SimpleGraph {v // v ∈ G.vertices}) = G.inducedᶜ :=
    Graph.induced_compl G
  exact (colorable_iff_compl_isCliqueCoverable G.induced c).mpr (hcomp ▸ hcov_c)

private lemma greedyPacking_lt_two_mul_guaranteeParam {x : ChromaticNumberInstance}
    (hfalse : hasSmallPrefixCover x x.graph.compl (greedyTrianglePacking x.graph.compl) = false) :
    (greedyTrianglePacking x.graph.compl).length < 2 * guaranteeParam x := by
  by_contra hge
  push Not at hge
  set G := x.graph
  set Gbar := G.compl
  set T := greedyTrianglePacking Gbar
  set k := guaranteeParam x
  have hcomp : (Gbar.induced : SimpleGraph {v // v ∈ G.vertices}) = G.inducedᶜ :=
    Graph.induced_compl G
  have hcard : Fintype.card {v // v ∈ Gbar.vertices} = Gbar.distinctVertices.length :=
    card_vertices_eq_distinctVertices Gbar
  have hindep : Gbar.induced.indepNum = G.induced.cliqueNum := by
    have heq : Gbar.induced.indepNum = G.inducedᶜ.indepNum :=
      congrArg (fun H : SimpleGraph {v // v ∈ G.vertices} => H.indepNum) hcomp
    rw [heq, SimpleGraph.indepNum_compl]
  have hmatch : matchingNum Gbar.induced = matchingNum G.inducedᶜ :=
    congrArg (fun H : SimpleGraph {v // v ∈ G.vertices} => matchingNum H) hcomp
  have hno_s : ∀ s ≤ T.length, x.colors < guaranteePrefixCover Gbar T s := by
    intro s hs
    have hmem : s ∈ List.range (T.length + 1) := List.mem_range.mpr (by omega)
    have hf : decide (guaranteePrefixCover Gbar T s ≤ x.colors) = false := by
      have h1 := List.any_eq_false.mp hfalse s hmem
      simpa using h1
    exact Nat.lt_of_not_ge (of_decide_eq_false hf)
  by_cases hk0 : k = 0
  · have hle_c : G.induced.cliqueNum + matchingNum G.inducedᶜ ≤ x.colors := by
      dsimp only [k, guaranteeParam, G] at hk0 ⊢; omega
    have hcov0 := hno_s 0 (Nat.zero_le _)
    have hdel0 : (deleteVertices Gbar (flatTriVerts (T.take 0))).maximumMatching.length =
        matchingNum Gbar.induced := by
      have hnil : flatTriVerts [] = [] :=
        List.eq_nil_of_length_eq_zero (by rw [length_flatTriVerts]; rfl)
      rw [List.take_zero, hnil, length_maximumMatching_deleteVertices]
      have hiso : Gbar.induced.induce {v : {x // x ∈ Gbar.vertices} | v.1 ∉ ([] : List ℕ)} ≃g
          Gbar.induced :=
        { toFun := Subtype.val
          invFun := fun v => ⟨v, by simp⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      exact matchingNum_congr hiso
    obtain ⟨f, g, hf, hg, hfg, hadj⟩ := exists_max_matching_pairs Gbar.induced
    let Mv : Finset {v // v ∈ Gbar.vertices} := Finset.univ.image f ∪ Finset.univ.image g
    let I : Finset {v // v ∈ Gbar.vertices} := Finset.univ \ Mv
    have hMcard : Mv.card = 2 * matchingNum Gbar.induced := card_matching_verts hf hg hfg
    have hMle : 2 * matchingNum Gbar.induced ≤ Gbar.distinctVertices.length := by
      rw [← hcard]; exact hMcard ▸ Mv.card_le_univ
    have hIindep : Gbar.induced.IsIndepSet (I : Set {v // v ∈ Gbar.vertices}) :=
      isIndepSet_compl_matching_verts hf hg hfg hadj
    have hIle : I.card ≤ Gbar.induced.indepNum := hIindep.card_le_indepNum
    have hIcard : I.card = Gbar.distinctVertices.length - 2 * matchingNum Gbar.induced := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard, hMcard]
    simp only [guaranteePrefixCover, mul_zero, Nat.sub_zero, hdel0] at hcov0
    omega
  · have hsum : x.colors + k = G.induced.cliqueNum + matchingNum G.inducedᶜ := by
      dsimp only [k, guaranteeParam, G] at hk0 ⊢; omega
    have hcov_2k := hno_s (2 * k) hge
    have htake := greedyTrianglePacking_take_spec Gbar hge
    set T' := T.take (2 * k)
    set P := triListToFinset Gbar T'
    set S_fin : Finset {v // v ∈ Gbar.vertices} := P.biUnion id
    have hScard : S_fin.card = 6 * k := by rw [htake.1.card_biUnion, htake.2.1]; omega
    have hSle : 6 * k ≤ Gbar.distinctVertices.length := by
      rw [← hcard]; exact hScard ▸ S_fin.card_le_univ
    have hS_set : (S_fin : Set {v // v ∈ Gbar.vertices})ᶜ =
        {v : {x // x ∈ Gbar.vertices} | v.1 ∉ flatTriVerts T'} := by
      dsimp only [S_fin, P]; rw [htake.2.2]; ext v; simp [mem_modFinset_iff]
    have hμ_eq : (deleteVertices Gbar (flatTriVerts T')).maximumMatching.length =
        matchingNum (Gbar.induced.induce (S_fin : Set {v // v ∈ Gbar.vertices})ᶜ) := by
      rw [length_maximumMatching_deleteVertices, hS_set]
    set μ_out := matchingNum (Gbar.induced.induce (S_fin : Set {v // v ∈ Gbar.vertices})ᶜ)
    obtain ⟨fOut, gOut, hfOut, hgOut, hfgOut, -⟩ :=
      exists_max_matching_pairs (Gbar.induced.induce (S_fin : Set {v // v ∈ Gbar.vertices})ᶜ)
    have hMout_le : 2 * μ_out ≤ Gbar.distinctVertices.length - 6 * k := by
      have h1 := card_matching_verts hfOut hgOut hfgOut
      have h2 : (Finset.univ.image fOut ∪ Finset.univ.image gOut).card ≤
          Fintype.card {v : {x // x ∈ Gbar.vertices} // v ∉ S_fin} := Finset.card_le_univ _
      rw [h1, Fintype.card_subtype_compl, Fintype.card_coe, hcard, hScard] at h2
      exact h2
    have hineq : μ_out + ((Gbar.distinctVertices.length - 6 * k) - 2 * μ_out) + 3 * k ≤
        G.induced.cliqueNum + matchingNum G.inducedᶜ := by
      have h := claim_ineq htake.1 htake.2.1
      rw [hcard, hindep, hmatch] at h
      exact h
    simp only [guaranteePrefixCover] at hcov_2k
    change x.colors < Gbar.distinctVertices.length - 2 * (2 * k) -
      (deleteVertices Gbar (flatTriVerts T')).maximumMatching.length at hcov_2k
    rw [hμ_eq] at hcov_2k
    omega

/-- **Theorem (`thm:guarantee`, `main.tex:249-253`, `main.tex:782-879`)**:
`ChromaticNumber` parameterized below the structural guarantee `ω(G) + μ(Gᶜ)`
(parameter `k = ω(G) + μ(Gᶜ) - c`) can be solved in one-sided `RP` randomized time `O*(2 ^ (6k))`
(zero false positives, false-negative error at most `1 / 3`, with no oracle for `ω(G)` or `k`). -/
theorem thm_guarantee :
    SolvesWithErrorInExpTime (PromiseProblem.ofSet ChromaticNumber) encChromaticNumber
      (ErrorModel.oneSidedRP (1 / 3) (by norm_num) (by norm_num))
      guaranteeParam 6 := by
  have h := lemma_main.of_promiseReduction (X := PromiseProblem.ofSet ChromaticNumber)
    (Y := CoK3FreeModulatorColoring) (μA := guaranteeParam) (r := guaranteeToModulator)
    computableInPolyTime_guaranteeToModulator
    (fun x hx => ?_) (fun x hx => ?_) (c := 6) (fun x => ?_) (by norm_num)
  · simpa only [Nat.cast_ofNat, mul_one] using h
  · unfold guaranteeToModulator
    by_cases hscan :
        hasSmallPrefixCover x x.graph.compl (greedyTrianglePacking x.graph.compl) = true
    · rw [ite_eq_left hscan]
      exact trivialYesMod_mem
    · rw [ite_eq_right hscan]
      exact ⟨greedyModulator_isCoK3Free x.graph, hx⟩
  · unfold guaranteeToModulator
    by_cases hscan :
        hasSmallPrefixCover x x.graph.compl (greedyTrianglePacking x.graph.compl) = true
    · exfalso
      obtain ⟨s, hs_rng, hs_le⟩ := List.any_eq_true.mp hscan
      have hs : s ≤ (greedyTrianglePacking x.graph.compl).length := by
        have := List.mem_range.mp hs_rng; omega
      exact hx (colorable_of_prefixCover_le hs (of_decide_eq_true hs_le))
    · rw [ite_eq_right hscan]
      exact ⟨greedyModulator_isCoK3Free x.graph, hx⟩
  · unfold guaranteeToModulator
    by_cases hscan :
        hasSmallPrefixCover x x.graph.compl (greedyTrianglePacking x.graph.compl) = true
    · rw [ite_eq_left hscan]; simp
    · rw [ite_eq_right hscan]
      dsimp only
      rw [length_flatTriVerts]
      have hfalse : hasSmallPrefixCover x x.graph.compl
          (greedyTrianglePacking x.graph.compl) = false := Bool.eq_false_iff.mpr hscan
      have hlt := greedyPacking_lt_two_mul_guaranteeParam hfalse
      omega

/-- Explicit `(G, c, k)` instance for `(ω(G) + μ(Gᶜ) - k)`-Coloring (`thm:guarantee`). -/
@[ext]
structure BelowGuaranteeInstance where
  /-- The input graph `G`. -/
  graph : Graph
  /-- The target number of colors `c = ω(G) + μ(Gᶜ) - k`. -/
  colors : ℕ
  /-- The below-guarantee parameter `k ≥ 1`. -/
  param : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Canonical binary encoding of `BelowGuaranteeInstance`. -/
enc_structure encBelowGuarantee : BelowGuaranteeInstance where
  graph : encGraph,
  colors : encNat,
  param : encNat

attribute [local fun_prop] encBelowGuarantee_graph_polyTime encBelowGuarantee_colors_polyTime
  encBelowGuarantee_param_polyTime encBelowGuarantee_mk_polyTime

/-- Promise problem for **`(ω(G) + μ(Gᶜ) - k)`-Coloring** (`thm:guarantee`, `main.tex:249-253`):
valid instances satisfy `1 ≤ k` and `c = ω(G) + μ(Gᶜ) - k`, and YES instances are those where `G`
is `c`-colorable. -/
@[expose] def BelowGuaranteeColoring : PromiseProblem BelowGuaranteeInstance where
  yes := {x | 1 ≤ x.param ∧
    x.colors = x.graph.induced.cliqueNum + matchingNum x.graph.inducedᶜ - x.param ∧
    x.graph.induced.Colorable x.colors}
  no := {x | 1 ≤ x.param ∧
    x.colors = x.graph.induced.cliqueNum + matchingNum x.graph.inducedᶜ - x.param ∧
    ¬x.graph.induced.Colorable x.colors}
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 => h2.2.2 h1.2.2

/-- Explicit `(G, c, k)` promise corollary of `thm_guarantee` (`thm:guarantee`,
`main.tex:249-253`): when `1 ≤ k` and `c = ω(G) + μ(Gᶜ) - k`, `c`-Coloring is solved in one-sided
`RP` time `O*(2 ^ (6k))` parameterized directly by `k`. -/
theorem thm_guarantee_below :
    SolvesWithErrorInExpTime BelowGuaranteeColoring encBelowGuarantee
      (ErrorModel.oneSidedRP (1 / 3) (by norm_num) (by norm_num))
      BelowGuaranteeInstance.param 6 := by
  let r : BelowGuaranteeInstance → ModulatorInstance := fun x =>
    let y := guaranteeToModulator ⟨x.graph, x.colors⟩
    if decide (y.modulator.length ≤ 6 * x.param) then y else ⟨⟨[], []⟩, 0, []⟩
  have hr : ComputableInPolyTime r encBelowGuarantee encModulatorInstance := by
    have hproj : ComputableInPolyTime
        (fun x : BelowGuaranteeInstance => (⟨x.graph, x.colors⟩ : ChromaticNumberInstance))
        encBelowGuarantee encChromaticNumber :=
      encChromaticNumber_mk_polyTime
        (encBelowGuarantee_graph_polyTime ComputableInPolyTime.id')
        (encBelowGuarantee_colors_polyTime ComputableInPolyTime.id')
    have hy : ComputableInPolyTime
        (fun x : BelowGuaranteeInstance => guaranteeToModulator ⟨x.graph, x.colors⟩)
        encBelowGuarantee encModulatorInstance := by
      simpa only [Function.comp_def] using computableInPolyTime_guaranteeToModulator.comp hproj
    have hlen : ComputableInPolyTime
        (fun x : BelowGuaranteeInstance =>
          (guaranteeToModulator ⟨x.graph, x.colors⟩).modulator.length)
        encBelowGuarantee encNat := by
      simpa only [Function.comp_def] using
        ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.length_list encNat).comp
            (encModulatorInstance_modulator_polyTime hy))
    have h6k : ComputableInPolyTime (fun x : BelowGuaranteeInstance => 6 * x.param)
        encBelowGuarantee encNat :=
      ComputableInPolyTime.binary_mul' (const 6)
        (encBelowGuarantee_param_polyTime ComputableInPolyTime.id')
    exact ComputableInPolyTime.ite' (ComputableInPolyTime.binary_le' hlen h6k) hy
      (const (encOut := encModulatorInstance) ⟨⟨[], []⟩, 0, []⟩)
  have hgp_le : ∀ x : BelowGuaranteeInstance,
      x.colors = x.graph.induced.cliqueNum + matchingNum x.graph.inducedᶜ - x.param →
      guaranteeParam ⟨x.graph, x.colors⟩ ≤ x.param := fun x hc => by
    dsimp only [guaranteeParam]; omega
  have hlen_le : ∀ x : BelowGuaranteeInstance,
      x.colors = x.graph.induced.cliqueNum + matchingNum x.graph.inducedᶜ - x.param →
      (guaranteeToModulator ⟨x.graph, x.colors⟩).modulator.length ≤ 6 * x.param := fun x hc => by
    unfold guaranteeToModulator
    by_cases hscan : hasSmallPrefixCover ⟨x.graph, x.colors⟩ x.graph.compl
        (greedyTrianglePacking x.graph.compl) = true
    · rw [ite_eq_left hscan]; simp
    · rw [ite_eq_right hscan]
      dsimp only
      rw [length_flatTriVerts]
      have hfalse := Bool.eq_false_iff.mpr hscan
      have hlt := greedyPacking_lt_two_mul_guaranteeParam hfalse
      dsimp only at hlt
      have hgp := hgp_le x hc
      omega
  have h := lemma_main.of_promiseReduction (X := BelowGuaranteeColoring)
    (Y := CoK3FreeModulatorColoring) (μA := BelowGuaranteeInstance.param) (r := r) hr
    (fun x hx => ?_) (fun x hx => ?_) (c := 6) (fun x => ?_) (by norm_num)
  · simpa only [Nat.cast_ofNat, mul_one] using h
  · dsimp only [r]
    rw [ite_eq_left (decide_eq_true (hlen_le x hx.2.1))]
    unfold guaranteeToModulator
    by_cases hscan : hasSmallPrefixCover ⟨x.graph, x.colors⟩ x.graph.compl
        (greedyTrianglePacking x.graph.compl) = true
    · rw [ite_eq_left hscan]; exact trivialYesMod_mem
    · rw [ite_eq_right hscan]; exact ⟨greedyModulator_isCoK3Free x.graph, hx.2.2⟩
  · dsimp only [r]
    rw [ite_eq_left (decide_eq_true (hlen_le x hx.2.1))]
    unfold guaranteeToModulator
    by_cases hscan : hasSmallPrefixCover ⟨x.graph, x.colors⟩ x.graph.compl
        (greedyTrianglePacking x.graph.compl) = true
    · exfalso
      obtain ⟨s, hs_rng, hs_le⟩ := List.any_eq_true.mp hscan
      have hs : s ≤ (greedyTrianglePacking x.graph.compl).length := by
        have := List.mem_range.mp hs_rng; omega
      exact hx.2.2 (colorable_of_prefixCover_le hs (of_decide_eq_true hs_le))
    · rw [ite_eq_right hscan]; exact ⟨greedyModulator_isCoK3Free x.graph, hx.2.2⟩
  · dsimp only [r]
    by_cases hle : (guaranteeToModulator ⟨x.graph, x.colors⟩).modulator.length ≤ 6 * x.param
    · rw [ite_eq_left (decide_eq_true hle)]; omega
    · rw [ite_eq_right (by simp [hle])]; simp

/-- Native fair-coin `MultiTapePTM` compilation of `thm_guarantee` (`thm:guarantee`,
`main.tex:249-253`). -/
theorem thm_guarantee_ptm :
    ∃ (e c : ℕ) (clock : ChromaticNumberInstance → ℕ) (k : ℕ) (State : Type) (_ : Finite State)
      (machine : MultiTapePTM k Bool State),
      (∀ x, (clock x : ℝ) ≤ c * (2 ^ ((6 : ℝ) * guaranteeParam x) *
        ((encChromaticNumber x).length + 1) ^ e) + c) ∧
      (∀ x, ∀ final ∈ (ProbComp.eval
          (machine.runClosedConfigFrom (clock x)
            (machine.initialConfig (encChromaticNumber x)))).support,
          final.tapes.state = none) ∧
      (∀ x ∈ ChromaticNumber,
        2 / 3 ≤ ((ProbComp.eval (machine.runClosed (clock x)
            (encChromaticNumber x))) [true]).toReal ∧
        ((ProbComp.eval (machine.runClosed (clock x)
            (encChromaticNumber x))) [false]).toReal ≤ 1 / 3) ∧
      ∀ x ∉ ChromaticNumber,
        ((ProbComp.eval (machine.runClosed (clock x)
            (encChromaticNumber x))) [true]).toReal ≤ 0 := by
  obtain ⟨e, he⟩ := thm_guarantee
  obtain ⟨c, clock, k, State, hfin, machine, hclk, hhalt, hyes, hno⟩ :=
    exists_ptm_of_solvesWithErrorInTimeO (fun _ => by positivity) he
  refine ⟨e, c, clock, k, State, hfin, machine, hclk, hhalt, fun x hx => ?_, fun x hx => ?_⟩
  · have h := hyes x hx; dsimp only [ErrorModel.oneSidedRP] at h; constructor <;> linarith
  · simpa [ErrorModel.oneSidedRP] using hno x hx

end Papers.arxiv_2509_12347
