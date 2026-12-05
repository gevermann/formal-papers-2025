module

public import Papers.arxiv_2512_17071.ExtensionSwapConn
public import Papers.arxiv_2512_17071.InverseLimitGraphing
public import Papers.arxiv_2512_17071.PreimageEqualize

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kun, László Márton Tóth,
   "Graphings with few circulations", arXiv:2512.17071, https://arxiv.org/abs/2512.17071.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Uniform Extension Core: Swap-to-Equalize Packaging

Packages the uniform pipeline from any `C : AssembledCore G β K M_n D_n deg` and
`W : StubWalkData G ι` through `swapGraph` (`ExtensionSwap`, `ExtensionSwapConn`) and
`eqGraph` (`PreimageEqualize`), proving all graph-level properties of Kun–Tóth
(`arXiv:2512.17071`, Section 3.3.2, `\label{lemma:extension}`):
1. `IsDProperStep` and the universal inner-product perturbation lemma
   `abs_finiteEdgeInner_sub_le_of_good`.
2. Non-bipartiteness preservation (`not_isBipartiteGraph_swapGraph_of_piece`,
   `extGraph_not_isBipartite_of_piece`).
3. Uniform `O(1 / K)` vertex and edge-preimage gap bounds for `swapHom`, with `K`-independent
   threshold `extKThresh`.
4. Packaged equalized extension (`extGraph`, `extHom`, `extPot`, `extBadVerts`) with
   `deg`-regularity, connectivity, `IsDProperStep`, `< θ` bad-vertex fraction, local bijectivity
   and exact `β`-gradients outside `extBadVerts`, potential bounds, and `2 * |V| ≤ |ExtVert|`.

Proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17071

universe u₁ u₂

section ProperStepAndInnerPerturb

/-- Single-step `d`-proper homomorphism: `f : W → V` maps `H`-edges to `G`-edges between finite
`d`-regular graphs with uniform vertex and directed-edge preimage cardinality `c ≥ 1`. -/
def IsDProperStep {W V : Type*} [Fintype W] [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) (d : ℕ) : Prop :=
  (∀ u v, H.Adj u v → G.Adj (f u) (f v)) ∧
  (∀ u : W, (H.neighborSet u).ncard = d) ∧
  (∀ x : V, (G.neighborSet x).ncard = d) ∧
  ∃ c : ℕ, 1 ≤ c ∧ Fintype.card W = c * Fintype.card V ∧
    (∀ x : V, {w : W | f w = x}.ncard = c) ∧
    (∀ x y : V, G.Adj x y →
      {p : W × W | H.Adj p.1 p.2 ∧ f p.1 = x ∧ f p.2 = y}.ncard = c)

lemma isDProperStep_def {W V : Type*} [Fintype W] [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) (d : ℕ) :
    IsDProperStep H G f d =
      ((∀ u v, H.Adj u v → G.Adj (f u) (f v)) ∧ (∀ u : W, (H.neighborSet u).ncard = d) ∧
      (∀ x : V, (G.neighborSet x).ncard = d) ∧
      ∃ c : ℕ, 1 ≤ c ∧ Fintype.card W = c * Fintype.card V ∧
        (∀ x : V, {w : W | f w = x}.ncard = c) ∧
        (∀ x y : V, G.Adj x y →
          {p : W × W | H.Adj p.1 p.2 ∧ f p.1 = x ∧ f p.2 = y}.ncard = c)) := by rfl

lemma isDProperStep_iff {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V} {d : ℕ} :
    IsDProperStep H G f d ↔
      (∀ u v, H.Adj u v → G.Adj (f u) (f v)) ∧ (∀ u : W, (H.neighborSet u).ncard = d) ∧
      (∀ x : V, (G.neighborSet x).ncard = d) ∧
      ∃ c : ℕ, 1 ≤ c ∧ Fintype.card W = c * Fintype.card V ∧
        (∀ x : V, {w : W | f w = x}.ncard = c) ∧
        (∀ x y : V, G.Adj x y →
          {p : W × W | H.Adj p.1 p.2 ∧ f p.1 = x ∧ f p.2 = y}.ncard = c) := by rfl

lemma IsDProperSeq.step {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) (n : ℕ) : IsDProperStep (G (n + 1)) (G n) (f n) d := by
  rw [isDProperSeq_def] at hprop
  rcases hprop with ⟨hhom, hreg, c, hcard, hvfib, hefib⟩
  exact ⟨hhom n, hreg (n + 1), hreg n, c n, (hcard n).1, (hcard n).2, hvfib n, hefib n⟩

theorem isDProperSeq_of_steps {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hstep : ∀ n : ℕ, IsDProperStep (G (n + 1)) (G n) (f n) d) : IsDProperSeq G f d := by
  rw [isDProperSeq_def]
  have hc : ∀ n : ℕ, ∃ c : ℕ, 1 ≤ c ∧ Fintype.card (V (n + 1)) = c * Fintype.card (V n) ∧
      (∀ x : V n, {w : V (n + 1) | f n w = x}.ncard = c) ∧
      (∀ x y : V n, (G n).Adj x y →
        {p : V (n + 1) × V (n + 1) |
          (G (n + 1)).Adj p.1 p.2 ∧ f n p.1 = x ∧ f n p.2 = y}.ncard = c) :=
    fun n ↦ (hstep n).2.2.2
  choose c hc1 hcard hvfib hefib using hc
  refine ⟨fun n ↦ (hstep n).1, fun n ↦ ?_, c, fun n ↦ ⟨hc1 n, hcard n⟩, hvfib, hefib⟩
  cases n with | zero => exact (hstep 0).2.2.1 | succ k => exact (hstep k).2.1

/-- Universal inner-product perturbation bound across any `deg`-regular step with uniform vertex
fibers. -/
theorem abs_finiteEdgeInner_sub_le_of_regular {W V : Type*} [Fintype W] [Fintype V]
    [Nonempty W] [Nonempty V] {H : SimpleGraph W} {G : SimpleGraph V} {deg : ℕ}
    (hdeg : 1 ≤ deg) (hH : ∀ u : W, (H.neighborSet u).ncard = deg)
    (hG : ∀ x : V, (G.neighborSet x).ncard = deg) {f : W → V}
    (hfib : ∀ x : V, {w : W | f w = x}.ncard * Fintype.card V = Fintype.card W)
    (U : Set W) {M : ℝ} (hM : 0 ≤ M) {α₁ α₂ : W × W → ℝ} {α₁₀ α₂₀ : V × V → ℝ}
    (hα₁ : ∀ u v, H.Adj u v → |α₁ (u, v)| ≤ M) (hα₂ : ∀ u v, H.Adj u v → |α₂ (u, v)| ≤ M)
    (hα₁₀ : ∀ x y, G.Adj x y → |α₁₀ (x, y)| ≤ M) (hα₂₀ : ∀ x y, G.Adj x y → |α₂₀ (x, y)| ≤ M)
    (hbij : ∀ u ∉ U, Set.BijOn f (H.neighborSet u) (G.neighborSet (f u)))
    (heq : ∀ u ∉ U, ∀ v, H.Adj u v →
      α₁ (u, v) = α₁₀ (f u, f v) ∧ α₂ (u, v) = α₂₀ (f u, f v)) :
    |finiteEdgeInner H α₁ α₂ - finiteEdgeInner G α₁₀ α₂₀| ≤
      2 * ((U.ncard : ℝ) / (Fintype.card W : ℝ)) * M ^ 2 := by
  classical
  let S_H : W → ℝ := fun u ↦ ∑ v ∈ H.neighborFinset u, α₁ (u, v) * α₂ (u, v)
  let S_G : V → ℝ := fun x ↦ ∑ y ∈ G.neighborFinset x, α₁₀ (x, y) * α₂₀ (x, y)
  have hdegH : ∀ u : W, H.degree u = deg := fun u ↦ by
    rw [← SimpleGraph.ncard_neighborSet, hH u]
  have hdegG : ∀ x : V, G.degree x = deg := fun x ↦ by
    rw [← SimpleGraph.ncard_neighborSet, hG x]
  have hW_pos : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < deg := Nat.cast_pos.mpr (by omega)
  have hinnerH : finiteEdgeInner H α₁ α₂ =
      (∑ u : W, S_H u) / ((deg : ℝ) * Fintype.card W) := by
    rw [finiteEdgeInner_eq_sum_neighborFinset]
    simp only [hdegH, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, S_H]
  have hinnerG_V : finiteEdgeInner G α₁₀ α₂₀ =
      (∑ x : V, S_G x) / ((deg : ℝ) * Fintype.card V) := by
    rw [finiteEdgeInner_eq_sum_neighborFinset]
    simp only [hdegG, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, S_G]
  have hsum_SG : (Fintype.card V : ℝ) * ∑ u : W, S_G (f u) =
      (Fintype.card W : ℝ) * ∑ x : V, S_G x := by
    have hfib_sum : ∑ u : W, S_G (f u) =
        ∑ x : V, ({w : W | f w = x}.ncard : ℝ) * S_G x := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset W))
        (t := (Finset.univ : Finset V)) (g := f) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hterm : ∑ u ∈ Finset.univ.filter (fun w : W ↦ f w = x), S_G (f u) =
          ∑ _u ∈ Finset.univ.filter (fun w : W ↦ f w = x), S_G x :=
        Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
      rw [hterm, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_coe_finset,
        show (Finset.univ.filter (fun w : W ↦ f w = x) : Set W) = {w : W | f w = x} by
          ext w; simp]
    rw [hfib_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx : (({w : W | f w = x}.ncard : ℝ) * Fintype.card V) = Fintype.card W := by
      exact_mod_cast hfib x
    calc (Fintype.card V : ℝ) * (({w : W | f w = x}.ncard : ℝ) * S_G x)
        = (({w : W | f w = x}.ncard : ℝ) * Fintype.card V) * S_G x := by ring
      _ = Fintype.card W * S_G x := by rw [hx]
  have hinnerG : finiteEdgeInner G α₁₀ α₂₀ =
      (∑ u : W, S_G (f u)) / ((deg : ℝ) * Fintype.card W) := by
    rw [hinnerG_V, div_eq_div_iff (mul_ne_zero hd_pos.ne' hV_pos.ne')
      (mul_ne_zero hd_pos.ne' hW_pos.ne')]
    calc (∑ x : V, S_G x) * ((deg : ℝ) * Fintype.card W)
        = deg * (Fintype.card W * ∑ x : V, S_G x) := by ring
      _ = deg * (Fintype.card V * ∑ u : W, S_G (f u)) := by rw [← hsum_SG]
      _ = (∑ u : W, S_G (f u)) * ((deg : ℝ) * Fintype.card V) := by ring
  have hgood : ∀ u : W, u ∉ U → S_H u = S_G (f u) := fun u hu ↦ by
    have hbij_u := hbij u hu
    have h1 : S_H u = ∑ v ∈ H.neighborFinset u, α₁₀ (f u, f v) * α₂₀ (f u, f v) :=
      Finset.sum_congr rfl fun v hv ↦ by
        rcases heq u hu v ((SimpleGraph.mem_neighborFinset H u v).mp hv) with ⟨e1, e2⟩
        rw [e1, e2]
    rw [h1]
    exact Finset.sum_bij (fun v _ ↦ f v)
      (fun v hv ↦ (SimpleGraph.mem_neighborFinset G (f u) (f v)).mpr
        (hbij_u.mapsTo ((SimpleGraph.mem_neighborFinset H u v).mp hv)))
      (fun v₁ hv₁ v₂ hv₂ hfeq ↦ hbij_u.injOn
        ((SimpleGraph.mem_neighborFinset H u v₁).mp hv₁)
        ((SimpleGraph.mem_neighborFinset H u v₂).mp hv₂) hfeq)
      (fun y hy ↦ by
        obtain ⟨v, hv, hfv⟩ := hbij_u.surjOn ((SimpleGraph.mem_neighborFinset G (f u) y).mp hy)
        exact ⟨v, (SimpleGraph.mem_neighborFinset H u v).mpr hv, hfv⟩)
      (fun _ _ ↦ rfl)
  have hbad_H : ∀ u : W, |S_H u| ≤ (deg : ℝ) * M ^ 2 := fun u ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| by
      calc ∑ v ∈ H.neighborFinset u, |α₁ (u, v) * α₂ (u, v)|
          ≤ ∑ _v ∈ H.neighborFinset u, M ^ 2 := Finset.sum_le_sum fun v hv ↦ by
            have hadj := (SimpleGraph.mem_neighborFinset H u v).mp hv
            rw [abs_mul, sq]; exact mul_le_mul (hα₁ u v hadj) (hα₂ u v hadj) (abs_nonneg _) hM
        _ = deg * M ^ 2 := by
            rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, hdegH u, nsmul_eq_mul]
  have hbad_G : ∀ x : V, |S_G x| ≤ (deg : ℝ) * M ^ 2 := fun x ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| by
      calc ∑ y ∈ G.neighborFinset x, |α₁₀ (x, y) * α₂₀ (x, y)|
          ≤ ∑ _y ∈ G.neighborFinset x, M ^ 2 := Finset.sum_le_sum fun y hy ↦ by
            have hadj := (SimpleGraph.mem_neighborFinset G x y).mp hy
            rw [abs_mul, sq]; exact mul_le_mul (hα₁₀ x y hadj) (hα₂₀ x y hadj) (abs_nonneg _) hM
        _ = deg * M ^ 2 := by
            rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, hdegG x, nsmul_eq_mul]
  have hsum_diff : ∑ u : W, (S_H u - S_G (f u)) =
      ∑ u ∈ Finset.univ.filter (fun u : W ↦ u ∈ U), (S_H u - S_G (f u)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset W) (fun u ↦ u ∈ U)]
    have hz : ∑ u ∈ Finset.univ.filter (fun u : W ↦ ¬ u ∈ U), (S_H u - S_G (f u)) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by rw [hgood u (Finset.mem_filter.mp hu).2, sub_self]
    rw [hz, add_zero]
  have hU_card : ((Finset.univ.filter (fun u : W ↦ u ∈ U)).card : ℝ) = U.ncard := by
    rw [← Set.ncard_coe_finset,
      show (Finset.univ.filter (fun u : W ↦ u ∈ U) : Set W) = U by ext u; simp]
  have habs_sum : |∑ u : W, (S_H u - S_G (f u))| ≤ (U.ncard : ℝ) * (2 * deg * M ^ 2) := by
    rw [hsum_diff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ u ∈ Finset.univ.filter (fun u : W ↦ u ∈ U), |S_H u - S_G (f u)|
        ≤ ∑ _u ∈ Finset.univ.filter (fun u : W ↦ u ∈ U), (2 * (deg : ℝ) * M ^ 2) :=
          Finset.sum_le_sum fun u _ ↦ (abs_sub _ _).trans (by linarith [hbad_H u, hbad_G (f u)])
      _ = (U.ncard : ℝ) * (2 * deg * M ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, hU_card]
  have hden_pos : (0 : ℝ) < (deg : ℝ) * Fintype.card W := mul_pos hd_pos hW_pos
  rw [hinnerH, hinnerG, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hden_pos]
  calc |∑ u : W, (S_H u - S_G (f u))| / ((deg : ℝ) * Fintype.card W)
      ≤ ((U.ncard : ℝ) * (2 * deg * M ^ 2)) / ((deg : ℝ) * Fintype.card W) :=
        div_le_div_of_nonneg_right habs_sum hden_pos.le
    _ = 2 * ((U.ncard : ℝ) / Fintype.card W) * M ^ 2 := by field_simp [hd_pos.ne', hW_pos.ne']

/-- Inner-product perturbation bound across any `IsDProperStep` homomorphism. -/
theorem abs_finiteEdgeInner_sub_le_of_good {W V : Type*} [Fintype W] [Fintype V]
    [Nonempty W] [Nonempty V] {H : SimpleGraph W} {G : SimpleGraph V} {deg : ℕ}
    (hdeg : 1 ≤ deg) {f : W → V} (hprop : IsDProperStep H G f deg)
    (U : Set W) {M : ℝ} (hM : 0 ≤ M) {α₁ α₂ : W × W → ℝ} {α₁₀ α₂₀ : V × V → ℝ}
    (hα₁ : ∀ u v, H.Adj u v → |α₁ (u, v)| ≤ M) (hα₂ : ∀ u v, H.Adj u v → |α₂ (u, v)| ≤ M)
    (hα₁₀ : ∀ x y, G.Adj x y → |α₁₀ (x, y)| ≤ M) (hα₂₀ : ∀ x y, G.Adj x y → |α₂₀ (x, y)| ≤ M)
    (hbij : ∀ u ∉ U, Set.BijOn f (H.neighborSet u) (G.neighborSet (f u)))
    (heq : ∀ u ∉ U, ∀ v, H.Adj u v →
      α₁ (u, v) = α₁₀ (f u, f v) ∧ α₂ (u, v) = α₂₀ (f u, f v)) :
    |finiteEdgeInner H α₁ α₂ - finiteEdgeInner G α₁₀ α₂₀| ≤
      2 * ((U.ncard : ℝ) / (Fintype.card W : ℝ)) * M ^ 2 := by
  rcases hprop with ⟨_, hH, hG, c, _, hcard, hvfib, _⟩
  exact abs_finiteEdgeInner_sub_le_of_regular hdeg hH hG
    (fun x ↦ by rw [hvfib x, hcard]) U hM hα₁ hα₂ hα₁₀ hα₂₀ hbij heq

end ProperStepAndInnerPerturb

section SwapNonBipartite

variable {V : Type u₁} {ι : Type u₂} [Fintype V] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n deg : ℕ}
  [Fintype (CopyStub G β K M_n D_n)]

/-- Every piece graph `C.P_graph p` embeds cleanly into `swapGraph` along any copy `r₀`. -/
lemma swapGraph_adj_inl_inr_piece
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)} {hdeg3 : 3 ≤ deg}
    {hD : 0 < D_n} {hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ)}
    {hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ)}
    (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι)
    (r₀ : ι → Fin (deg ^ 2)) (p : PieceIdx K ι) {u v : C.P_Vert p}
    (huv : (C.P_graph p).Adj u v) :
    (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj
      (Sum.inl (Sum.inr ⟨r₀, p, u⟩)) (Sum.inl (Sum.inr ⟨r₀, p, v⟩)) := by
  have hlist := isValidEdgeSwapList_swapList hβ hdeg3 hD hβ_bound hβ_den C W
  rw [iterEdgeSwapGraph_adj_iff hlist]
  refine Or.inl ⟨?_, fun sw hsw ↦ ?_⟩
  · rw [gadSubdivGraph_adj_inl_inl]
    refine ⟨asmGraph_adj_inr_inr.mpr ⟨rfl, rfl, huv⟩, fun rs heq ↦ ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [bridgeU_def] at h1; cases h1
    · rw [bridgeU_def] at h2; cases h2
  · obtain ⟨b, rs, hcan, rfl⟩ := (mem_swapList_iff C W hdeg3 hD sw).mp hsw
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨z, hz⟩ := gridSwapTuple_fst_eq C W hdeg3 hD b rs hcan
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [rw [hz] at h1; rw [hz] at h2]
      all_goals cases ‹_ = Sum.inr _›
    · obtain ⟨z, hz⟩ := gridSwapTuple_fth_eq C W hdeg3 hD b rs hcan
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [rw [hz] at h2; rw [hz] at h1]
      all_goals cases ‹_ = Sum.inr _›

/-- If some surgery piece `C.P_graph p` is non-bipartite, then `swapGraph` is non-bipartite. -/
theorem not_isBipartiteGraph_swapGraph_of_piece
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)} {hdeg3 : 3 ≤ deg}
    {hD : 0 < D_n} {hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ)}
    {hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ)}
    (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι)
    (p : PieceIdx K ι) (hnb : ¬ IsBipartiteGraph (C.P_graph p)) :
    ¬ IsBipartiteGraph (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W) := by
  intro hbip
  rw [isBipartiteGraph_iff] at hbip
  obtain ⟨col, hcol⟩ := hbip
  apply hnb
  let r₀ : ι → Fin (deg ^ 2) := fun _ ↦ ⟨0, Nat.pow_pos (by omega : 0 < deg)⟩
  rw [isBipartiteGraph_iff]
  exact ⟨fun u ↦ col (Sum.inl (Sum.inr ⟨r₀, p, u⟩)),
    fun u v huv ↦ hcol _ _ (swapGraph_adj_inl_inr_piece C W r₀ p huv)⟩

end SwapNonBipartite

section SwapPreimageBounds

variable {V : Type u₁} {ι : Type u₂} [Fintype V] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n deg : ℕ}
  [Fintype (CopyStub G β K M_n D_n)]

/-- `K`-independent extra-vertex constant for `SubdivVert C W` over `V₀`. -/
def extExtraConst (B_vert L_walk d_ι deg : ℕ) : ℕ :=
  B_vert * deg * (2 * d_ι + 4 * d_ι.choose 2) + (2 + 2 * L_walk * (deg - 1)) * (d_ι * deg)

/-- `K`-independent edge-preimage spread constant for `swapHom`. -/
def extDiffConst (B_vert L_walk d_ι deg cardV : ℕ) : ℕ :=
  2 * d_ι + deg * extExtraConst B_vert L_walk d_ι deg * cardV

/-- `K`-independent bad-vertex numerator constant for `extBadVerts`. -/
def extBadConst (B_vert L_walk d_ι deg cardV : ℕ) : ℕ :=
  extExtraConst B_vert L_walk d_ι deg + (2 * d_ι + 4 * d_ι.choose 2) +
    (2 * deg + 2) * (deg * extDiffConst B_vert L_walk d_ι deg cardV)

/-- Explicit box-scale threshold `K` guaranteeing equalization and `< θ` bad-vertex ratio. -/
noncomputable def extKThresh (B_vert L_walk d_ι deg cardV : ℕ) (θ : ℝ) : ℕ :=
  max 2 (max (4 * d_ι) (max (2 * extDiffConst B_vert L_walk d_ι deg cardV)
    (Nat.floor ((extBadConst B_vert L_walk d_ι deg cardV : ℝ) / θ) + 1)))

lemma card_V0_eq_card_V_mul {K M_n D_n deg : ℕ} (hD : 0 < D_n) :
    Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) =
      Fintype.card V * (K * M_n * (deg ^ 2 * D_n)) ^ Fintype.card ι := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_boxVert hD]
  rw [show K * M_n * (deg ^ 2 * D_n) = deg ^ 2 * (K * M_n * D_n) by ring, mul_pow]; ring

private lemma card_asmExtraVert_le_V0_nat [G.LocallyFinite] (hdeg : ∀ u, G.degree u = deg)
    (hK : 1 ≤ K) (C : AssembledCore G β K M_n D_n deg) :
    K * Fintype.card (AsmExtraVert C) ≤
      C.P_vertBound * deg * (2 * Fintype.card ι + 4 * (Fintype.card ι).choose 2) *
        Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) := by
  classical
  let _ : ∀ p, Fintype (C.P_Vert p) := C.P_fintype
  have hsome : K * ∑ m : OneTightIdx K ι, Fintype.card (C.P_Vert (some m)) ≤
      C.P_vertBound * deg * (2 * Fintype.card ι) * Fintype.card (BoxVert V ι K M_n D_n) := by
    have h1 : ∑ m : OneTightIdx K ι, Fintype.card (C.P_Vert (some m)) ≤
        C.P_vertBound * (deg * (oneTightVerts (V := V) (ι := ι) K M_n D_n).card) := calc
      ∑ m : OneTightIdx K ι, Fintype.card (C.P_Vert (some m))
          ≤ ∑ m : OneTightIdx K ι,
              C.P_vertBound * max 1 1 * (pieceStubs G β K M_n D_n (some m)).card :=
            Finset.sum_le_sum fun m _ ↦ C.P_card_le_some m
      _ = C.P_vertBound * ∑ m : OneTightIdx K ι, (pieceStubs G β K M_n D_n (some m)).card := by
            simp [Finset.mul_sum]
      _ ≤ C.P_vertBound * (deg * (oneTightVerts (V := V) (ι := ι) K M_n D_n).card) :=
            Nat.mul_le_mul_left _ (sum_card_pieceStubs_some_le hdeg)
    calc K * ∑ m : OneTightIdx K ι, Fintype.card (C.P_Vert (some m))
        ≤ K * (C.P_vertBound * (deg * (oneTightVerts (V := V) (ι := ι) K M_n D_n).card)) :=
          Nat.mul_le_mul_left K h1
      _ = C.P_vertBound * deg * (K * (oneTightVerts (V := V) (ι := ι) K M_n D_n).card) := by ring
      _ ≤ C.P_vertBound * deg * (2 * Fintype.card ι * Fintype.card (BoxVert V ι K M_n D_n)) :=
          Nat.mul_le_mul_left _ (card_oneTightVerts_le_nat (V := V) (ι := ι) K M_n D_n)
      _ = _ := by ring
  have hnone : K * Fintype.card (C.P_Vert none) ≤
      C.P_vertBound * deg * (4 * (Fintype.card ι).choose 2) *
        Fintype.card (BoxVert V ι K M_n D_n) := by
    have h1 : Fintype.card (C.P_Vert none) ≤
        C.P_vertBound * K * (deg * (geTwoTightVerts (V := V) (ι := ι) K M_n D_n).card) :=
      (C.P_card_le_none).trans (by
        rw [Nat.max_eq_left hK]; exact Nat.mul_le_mul_left _ (card_pieceStubs_none_le hdeg))
    calc K * Fintype.card (C.P_Vert none)
        ≤ K * (C.P_vertBound * K * (deg * (geTwoTightVerts (V := V) (ι := ι) K M_n D_n).card)) :=
          Nat.mul_le_mul_left K h1
      _ = C.P_vertBound * deg * (K ^ 2 * (geTwoTightVerts (V := V) (ι := ι) K M_n D_n).card) := by
          ring
      _ ≤ C.P_vertBound * deg *
            (4 * (Fintype.card ι).choose 2 * Fintype.card (BoxVert V ι K M_n D_n)) :=
          Nat.mul_le_mul_left _ (card_geTwoTightVerts_le_nat (V := V) (ι := ι) K M_n D_n)
      _ = _ := by ring
  have hcopy0 : K * Fintype.card ((p : PieceIdx K ι) × C.P_Vert p) ≤
      C.P_vertBound * deg * (2 * Fintype.card ι + 4 * (Fintype.card ι).choose 2) *
        Fintype.card (BoxVert V ι K M_n D_n) := by
    rw [Fintype.card_sigma, Fintype.sum_option, add_comm, mul_add]
    exact (Nat.add_le_add hsome hnone).trans_eq (by ring)
  have hR : Fintype.card (ι → Fin (deg ^ 2)) = (deg ^ 2) ^ Fintype.card ι := by simp
  have hextra_card : Fintype.card (AsmExtraVert C) =
      (deg ^ 2) ^ Fintype.card ι * Fintype.card ((p : PieceIdx K ι) × C.P_Vert p) := by
    rw [Fintype.card_congr (Equiv.sigmaEquivProd (ι → Fin (deg ^ 2))
      ((p : PieceIdx K ι) × C.P_Vert p)), Fintype.card_prod, hR]
  have hV0 : Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) =
      (deg ^ 2) ^ Fintype.card ι * Fintype.card (BoxVert V ι K M_n D_n) := by
    rw [Fintype.card_prod, hR]
  calc K * Fintype.card (AsmExtraVert C)
      = (deg ^ 2) ^ Fintype.card ι * (K * Fintype.card ((p : PieceIdx K ι) × C.P_Vert p)) := by
          rw [hextra_card]; ring
    _ ≤ (deg ^ 2) ^ Fintype.card ι * (C.P_vertBound * deg *
          (2 * Fintype.card ι + 4 * (Fintype.card ι).choose 2) *
          Fintype.card (BoxVert V ι K M_n D_n)) := Nat.mul_le_mul_left _ hcopy0
    _ = _ := by rw [hV0]; ring

private lemma card_bridgeIdx_le_V0_nat [G.LocallyFinite] (hdeg : ∀ u, G.degree u = deg)
    (hK : 1 ≤ K) (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ)) :
    K * Fintype.card (BridgeIdx G β K M_n D_n deg) ≤
      Fintype.card ι * deg * Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) := by
  have hstub := card_copyStub_le (G := G) (β := β) (K := K) (M_n := M_n) (D_n := D_n)
    hK hD hβ_bound hβ_den
  have hdir : dirEdgeCount G = deg * Fintype.card V := by
    rw [dirEdgeCount_eq_sum_degree]; simp [hdeg, mul_comm]
  have hR : Fintype.card (ι → Fin (deg ^ 2)) = (deg ^ 2) ^ Fintype.card ι := by simp
  have hV0 : Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) =
      (deg ^ 2) ^ Fintype.card ι * Fintype.card (BoxVert V ι K M_n D_n) := by
    rw [Fintype.card_prod, hR]
  calc K * Fintype.card (BridgeIdx G β K M_n D_n deg)
      = (deg ^ 2) ^ Fintype.card ι * (K * Fintype.card (CopyStub G β K M_n D_n)) := by
          rw [Fintype.card_prod, hR]; ring
    _ ≤ (deg ^ 2) ^ Fintype.card ι *
          (Fintype.card ι * dirEdgeCount G * (K * M_n * D_n) ^ Fintype.card ι) :=
          Nat.mul_le_mul_left _ hstub
    _ = _ := by rw [hV0, hdir, card_boxVert hD]; ring

/-- `O(1 / K)` bound on the excess vertices of `SubdivVert C W` over `V₀`. -/
theorem card_swapVert_sub_V0_le [G.LocallyFinite] (hdeg : ∀ u, G.degree u = deg)
    (hK : 1 ≤ K) (hD : 0 < D_n)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι) :
    K * (Fintype.card (SubdivVert C W) -
        Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n)) ≤
      extExtraConst C.P_vertBound (maxStubWalkLen W) (Fintype.card ι) deg *
        Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) := by
  have hcard := (card_swapVert hD hβ_bound hβ_den C W hdeg hK).1
  have hasm := card_asmVert C
  have hV0 : Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) =
      (deg ^ 2) ^ Fintype.card ι * Fintype.card (BoxVert V ι K M_n D_n) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hsub : Fintype.card (SubdivVert C W) -
      Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) =
      Fintype.card (AsmExtraVert C) +
        ∑ rs : BridgeIdx G β K M_n D_n deg, (2 + 2 * bridgeLen W rs * (deg - 1)) := by
    rw [hcard, hasm, ← hV0]; omega
  have hsum : ∑ rs : BridgeIdx G β K M_n D_n deg, (2 + 2 * bridgeLen W rs * (deg - 1)) ≤
      (2 + 2 * maxStubWalkLen W * (deg - 1)) * Fintype.card (BridgeIdx G β K M_n D_n deg) := by
    calc ∑ rs : BridgeIdx G β K M_n D_n deg, (2 + 2 * bridgeLen W rs * (deg - 1))
        ≤ ∑ _rs : BridgeIdx G β K M_n D_n deg, (2 + 2 * maxStubWalkLen W * (deg - 1)) :=
          Finset.sum_le_sum fun rs _ ↦ by have := bridgeLen_le_maxStubWalkLen W rs; gcongr
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hextra := card_asmExtraVert_le_V0_nat hdeg hK C
  have hbdry := card_bridgeIdx_le_V0_nat hdeg hK hD hβ_bound hβ_den
  rw [hsub, mul_add]
  have h2 : K * ∑ rs : BridgeIdx G β K M_n D_n deg, (2 + 2 * bridgeLen W rs * (deg - 1)) ≤
      (2 + 2 * maxStubWalkLen W * (deg - 1)) * (Fintype.card ι * deg) *
        Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) := by
    calc K * ∑ rs : BridgeIdx G β K M_n D_n deg, (2 + 2 * bridgeLen W rs * (deg - 1))
        ≤ (2 + 2 * maxStubWalkLen W * (deg - 1)) *
            (K * Fintype.card (BridgeIdx G β K M_n D_n deg)) := by
          linarith [Nat.mul_le_mul_left K hsum]
      _ ≤ (2 + 2 * maxStubWalkLen W * (deg - 1)) * (Fintype.card ι * deg *
            Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n)) :=
          Nat.mul_le_mul_left _ hbdry
      _ = _ := by ring
  dsimp only [extExtraConst]; linarith [hextra, h2]

private lemma mem_interiorVerts_iff_coord_bounds {K M_n D_n : ℕ} {x : BoxVert V ι K M_n D_n} :
    x ∈ interiorVerts K M_n D_n ↔
      ∀ b : ι, (M_n : ℚ) < (x.2 b).1 ∧ (x.2 b).1 ≤ (((K - 1) * M_n : ℕ) : ℚ) := by
  rw [mem_interiorVerts_iff]
  refine ⟨fun ⟨m, hm, hint⟩ b ↦ ?_, fun h ↦ ⟨cubeOfVertex x, inCube_cubeOfVertex x, ?_⟩⟩
  · have hnot : ¬ IsTightCoord K m b := fun hb ↦ by
      classical
      have hpos : 0 < tightCount K m := by
        rw [tightCount_def]
        exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
      rw [interiorBox_def] at hint; omega
    rw [isTightCoord_def] at hnot
    have hk := (m b).2; have h1 : 1 ≤ (m b).1 := by omega
    have h2 : (m b).1 + 1 ≤ K - 1 := by omega
    have hmb := (inCube_def M_n m x).mp hm b
    exact ⟨lt_of_le_of_lt (by exact_mod_cast Nat.le_mul_of_pos_left M_n h1) hmb.1,
      hmb.2.trans (by exact_mod_cast Nat.mul_le_mul_right M_n h2)⟩
  · classical
    rw [interiorBox_def, tightCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro b hb
    have htight := (Finset.mem_filter.mp hb).2; rw [isTightCoord_def] at htight
    have hcube := (inCube_def M_n (cubeOfVertex x) x).mp (inCube_cubeOfVertex x) b
    rcases htight with h0 | htop
    · have := (h b).1; have := hcube.2; rw [h0, zero_add, one_mul] at this; linarith
    · have := (h b).2; have := hcube.1
      have hk : (cubeOfVertex x b).1 = K - 1 := by omega
      rw [hk] at this; linarith

private lemma card_interiorVerts_filter_eq [DecidableEq V] (hK : 2 ≤ K) (hD : 0 < D_n) (u : V) :
    ((interiorVerts (V := V) (ι := ι) K M_n D_n).filter
        fun x : BoxVert V ι K M_n D_n ↦ x.1 = u).card =
      ((K - 2) * M_n * D_n) ^ Fintype.card ι := by
  classical
  have hD_pos : (0 : ℚ) < D_n := Nat.cast_pos.mpr hD
  let C_int : Finset (BoxCoord K M_n D_n) :=
    Finset.univ.filter fun q ↦ (M_n : ℚ) < q.1 ∧ q.1 ≤ (((K - 1) * M_n : ℕ) : ℚ)
  have hC_card : C_int.card = (K - 2) * M_n * D_n := by
    have hbij : C_int.card = (Finset.Icc (M_n * D_n + 1) ((K - 1) * M_n * D_n)).card :=
      Finset.card_bij (fun q _ ↦ boxCoordNat q)
        (fun q hq ↦ by
          have hq' := (Finset.mem_filter.mp hq).2
          rw [← boxCoordNat_cast q, lt_div_iff₀ hD_pos, div_le_iff₀ hD_pos] at hq'
          exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hq'.1, by exact_mod_cast hq'.2⟩)
        (fun _ _ _ _ h ↦ boxCoordNat_injective h)
        (fun a ha ↦ by
          rw [Finset.mem_Icc] at ha
          have hmem : ((a : ℚ) / D_n) ∈ boxCoords K M_n D_n :=
            mem_boxCoords_iff.mpr ⟨a, by omega, ha.2.trans (Nat.mul_le_mul_right D_n
              (Nat.mul_le_mul_right M_n (Nat.sub_le K 1))), rfl⟩
          refine ⟨⟨_, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [lt_div_iff₀ hD_pos, div_le_iff₀ hD_pos]
            exact ⟨by exact_mod_cast (by omega : M_n * D_n < a), by exact_mod_cast ha.2⟩
          · rw [boxCoordNat_def, div_mul_cancel₀ _ hD_pos.ne', Rat.num_natCast, Int.toNat_natCast])
    rw [hbij, Nat.card_Icc]
    have hle1 : M_n * D_n ≤ (K - 1) * M_n * D_n :=
      Nat.mul_le_mul_right D_n (Nat.le_mul_of_pos_left M_n (by omega : 0 < K - 1))
    have heq : (K - 1) * M_n * D_n = M_n * D_n + (K - 2) * M_n * D_n := by
      have : K - 1 = 1 + (K - 2) := by omega
      rw [this]; ring
    omega
  have hbij : ((interiorVerts (V := V) (ι := ι) K M_n D_n).filter
        fun x : BoxVert V ι K M_n D_n ↦ x.1 = u).card =
      (Fintype.piFinset fun _ : ι ↦ C_int).card :=
    Finset.card_bij (fun x _ ↦ x.2)
      (fun x hx ↦ by
        rw [Finset.mem_filter, mem_interiorVerts_iff_coord_bounds] at hx
        exact Fintype.mem_piFinset.mpr fun b ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1 b⟩)
      (fun _ hx₁ _ hx₂ heq ↦
        Prod.ext ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm) heq)
      (fun c hc ↦ ⟨(u, c), Finset.mem_filter.mpr ⟨mem_interiorVerts_iff_coord_bounds.mpr fun b ↦
        (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hc b)).2, rfl⟩, rfl⟩)
  rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hC_card]

/-- Lower bound on every undirected edge preimage of `swapHom` via interior `V₀`-edges. -/
theorem card_edgePreimage_swapHom_ge
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)) (hdeg3 : 3 ≤ deg) (hD : 0 < D_n)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (hι : 1 ≤ Fintype.card ι) (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι)
    (e : G.edgeSet) :
    ((K - 2) * M_n * D_n * deg ^ 2) ^ Fintype.card ι ≤
      (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e).card := by
  by_cases hK2 : K < 2
  · rw [show K - 2 = 0 by omega, zero_mul, zero_mul, zero_mul, zero_pow (by omega)]
    exact Nat.zero_le _
  have hK : 2 ≤ K := Nat.le_of_not_lt hK2
  rcases e with ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := hz
    rw [card_edgePreimage_eq_dir_ncard _ huv]
    classical
    let S := (Finset.univ : Finset (ι → Fin (deg ^ 2))) ×ˢ
      ((interiorVerts (V := V) (ι := ι) K M_n D_n).filter
        fun x : BoxVert V ι K M_n D_n ↦ x.1 = u)
    have hS_card : S.card = ((K - 2) * M_n * D_n * deg ^ 2) ^ Fintype.card ι := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        card_interiorVerts_filter_eq hK hD u, ← mul_pow]
      congr 1; ring
    rw [← hS_card]
    let D_e := Finset.univ.filter fun p : SubdivVert C W × SubdivVert C W ↦
      (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj p.1 p.2 ∧
        swapHom hβ hdeg3 hD hβ_bound hβ_den C W p.1 = u ∧
        swapHom hβ hdeg3 hD hβ_bound hβ_den C W p.2 = v
    rw [show {p : SubdivVert C W × SubdivVert C W |
        (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj p.1 p.2 ∧
        swapHom hβ hdeg3 hD hβ_bound hβ_den C W p.1 = u ∧
        swapHom hβ hdeg3 hD hβ_bound hβ_den C W p.2 = v} = (D_e : Set _) by
      ext p; simp [D_e], Set.ncard_coe_finset]
    have hlift : ∀ x : BoxVert V ι K M_n D_n, x ∈ interiorVerts K M_n D_n → x.1 = u →
        ∃ x' : BoxVert V ι K M_n D_n, x'.1 = v ∧ (boxCopyGraph G β hβ K M_n D_n).Adj x x' := by
      intro x hx hxu; rcases mem_interiorVerts_iff.mp hx with ⟨m, hm, hint⟩
      have huv' : G.Adj x.1 v := hxu ▸ huv
      have hex := (boxGraph_lift_existsUnique_iff_bounds (hβ := hβ) hD dvd_rfl hβ_den huv').mpr
        (interior_lift_bounds hint hm hβ_bound huv')
      exact ⟨hex.choose, hex.choose_spec.1.1, by
        rw [boxCopyGraph_def]; exact hex.choose_spec.1.2⟩
    let emb : ↥S ↪ SubdivVert C W × SubdivVert C W :=
      ⟨fun rx ↦ (Sum.inl (Sum.inl rx.1), Sum.inl (Sum.inl (rx.1.1,
        (hlift rx.1.2 (Finset.mem_filter.mp (Finset.mem_product.mp rx.2).2).1
          (Finset.mem_filter.mp (Finset.mem_product.mp rx.2).2).2).choose))),
        fun _ _ heq ↦ Subtype.ext (Sum.inl.inj (Sum.inl.inj (Prod.mk.inj heq).1))⟩
    have hD_sub : S.attach.map emb ⊆ D_e := by
      intro q hq
      obtain ⟨rx, _, rfl⟩ := Finset.mem_map.mp hq
      have hmem := Finset.mem_filter.mp (Finset.mem_product.mp rx.2).2
      have hspec := (hlift rx.1.2 hmem.1 hmem.2).choose_spec
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · exact ((swap_inl_clean hβ hdeg3 hD hβ_bound hβ_den C W).1 _ _).mpr
          (boxCopyUnionGraph_adj.mpr ⟨rfl, hspec.2⟩)
      · change swapHom hβ hdeg3 hD hβ_bound hβ_den C W (Sum.inl (Sum.inl rx.1)) = u
        rw [iterEdgeSwapHom_apply, subdivHom_inl, ← Prod.eta rx.1, asmHom_inl, hmem.2]
      · change swapHom hβ hdeg3 hD hβ_bound hβ_den C W (Sum.inl (Sum.inl _)) = v
        rw [iterEdgeSwapHom_apply, subdivHom_inl, asmHom_inl, hspec.1]
    have hcard_le := Finset.card_le_card hD_sub
    rwa [Finset.card_map, Finset.card_attach] at hcard_le

private lemma card_subdivVert_sdiff_V0
    (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι)
    [DecidableEq (SubdivVert C W)] :
    let V0Fin : Finset (SubdivVert C W) :=
      Finset.univ.map ⟨Sum.inl ∘ Sum.inl, Sum.inl_injective.comp Sum.inl_injective⟩
    (Finset.univ \ V0Fin).card =
      Fintype.card (SubdivVert C W) -
        Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) := by
  intro V0Fin
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ V0Fin), Finset.card_univ, Finset.card_map,
    Finset.card_univ]

private lemma card_dirEdge_nonV0_le [G.LocallyFinite] (hdeg : ∀ u, G.degree u = deg)
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)) (hdeg3 : 3 ≤ deg) (hD : 0 < D_n)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι) :
    let V0Fin : Finset (SubdivVert C W) :=
      Finset.univ.map ⟨Sum.inl ∘ Sum.inl, Sum.inl_injective.comp Sum.inl_injective⟩
    {q : SubdivVert C W × SubdivVert C W |
        (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj q.1 q.2 ∧ q.1 ∉ V0Fin}.ncard =
      deg * (Fintype.card (SubdivVert C W) -
        Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n)) := by
  classical
  intro V0Fin
  let EF := Finset.univ.filter fun q : SubdivVert C W × SubdivVert C W ↦
    (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj q.1 q.2 ∧ q.1 ∉ V0Fin
  rw [show {q : SubdivVert C W × SubdivVert C W |
      (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj q.1 q.2 ∧ q.1 ∉ V0Fin} = (EF : Set _) by
    ext; simp [EF], Set.ncard_coe_finset]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun q : SubdivVert C W × SubdivVert C W ↦ q.1) (s := EF) (t := Finset.univ \ V0Fin)
    (fun q hq ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2.2⟩)
  have hterm : ∀ x ∈ Finset.univ \ V0Fin,
      (EF.filter fun q : SubdivVert C W × SubdivVert C W ↦ q.1 = x).card = deg := fun x hx ↦ by
    have hnx : x ∉ V0Fin := (Finset.mem_sdiff.mp hx).2
    have hbij : (EF.filter fun q : SubdivVert C W × SubdivVert C W ↦ q.1 = x).card =
        ((swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).neighborFinset x).card :=
      Finset.card_bij (fun q _ ↦ q.2)
        (fun q hq ↦ (SimpleGraph.mem_neighborFinset _ x q.2).mpr
          ((Finset.mem_filter.mp hq).2 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1))
        (fun _ h1 _ h2 heq ↦ Prod.ext
          ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) heq)
        (fun y hy ↦ ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (SimpleGraph.mem_neighborFinset _ x y).mp hy, hnx⟩, rfl⟩, rfl⟩)
    rw [hbij, SimpleGraph.card_neighborFinset_eq_degree,
      swapGraph_degree hβ hdeg3 hD hβ_bound hβ_den C W hdeg x]
  rw [hfib, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
    card_subdivVert_sdiff_V0 C W, mul_comm]

/-- Upper bound on every undirected edge preimage of `swapHom`. -/
theorem card_edgePreimage_swapHom_le [G.LocallyFinite] (hdeg : ∀ u, G.degree u = deg)
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)) (hdeg3 : 3 ≤ deg) (hD : 0 < D_n)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι) (e : G.edgeSet) :
    (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e).card ≤
      (K * M_n * D_n * deg ^ 2) ^ Fintype.card ι +
        deg * (Fintype.card (SubdivVert C W) -
          Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n)) := by
  classical
  rcases e with ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := hz
    rw [card_edgePreimage_eq_dir_ncard _ huv]
    let V0Fin : Finset (SubdivVert C W) :=
      Finset.univ.map ⟨Sum.inl ∘ Sum.inl, Sum.inl_injective.comp Sum.inl_injective⟩
    let D_e : Set (SubdivVert C W × SubdivVert C W) :=
      {p | (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj p.1 p.2 ∧
        swapHom hβ hdeg3 hD hβ_bound hβ_den C W p.1 = u ∧
        swapHom hβ hdeg3 hD hβ_bound hβ_den C W p.2 = v}
    let D₁ : Set (SubdivVert C W × SubdivVert C W) := {p ∈ D_e | p.1 ∈ V0Fin ∧ p.2 ∈ V0Fin}
    let D₂ : Set (SubdivVert C W × SubdivVert C W) := {p ∈ D_e | p.1 ∉ V0Fin ∨ p.2 ∉ V0Fin}
    have hsub : D_e ⊆ D₁ ∪ D₂ := fun p hp ↦ by
      by_cases h1 : p.1 ∈ V0Fin <;> by_cases h2 : p.2 ∈ V0Fin
      · exact Or.inl ⟨hp, h1, h2⟩
      · exact Or.inr ⟨hp, Or.inr h2⟩
      · exact Or.inr ⟨hp, Or.inl h1⟩
      · exact Or.inr ⟨hp, Or.inl h1⟩
    have hD1_le : D₁.ncard ≤ (K * M_n * D_n * deg ^ 2) ^ Fintype.card ι := by
      by_cases hne : D₁.Nonempty
      · obtain ⟨p₀, hp₀⟩ := hne
        obtain ⟨a₀, _, _⟩ := Finset.mem_map.mp hp₀.2.1
        let fV0 : SubdivVert C W × SubdivVert C W →
            (ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n := fun p ↦
          match p.1 with | Sum.inl (Sum.inl a) => a | _ => a₀
        let TF : Finset ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) :=
          Finset.univ.filter fun a ↦ a.2.1 = u
        have hT_card : (TF : Set ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n)).ncard =
            (K * M_n * D_n * deg ^ 2) ^ Fintype.card ι := by
          rw [Set.ncard_coe_finset]
          have hbij : TF.card = Fintype.card ((ι → Fin (deg ^ 2)) × (ι → BoxCoord K M_n D_n)) :=
            Finset.card_bij (fun a _ ↦ (a.1, a.2.2)) (fun _ _ ↦ Finset.mem_univ _)
              (fun a₁ h1 a₂ h2 heq ↦ Prod.ext (Prod.mk.inj heq).1
                (Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
                  (Prod.mk.inj heq).2))
              (fun ⟨r, c⟩ _ ↦ ⟨(r, (u, c)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
          rw [hbij, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
            card_boxCoord hD, ← mul_pow]
          congr 1; ring
        refine (Set.ncard_le_ncard_of_injOn fV0 (fun p hp ↦ ?_) (fun p₁ h1 p₂ h2 heq ↦ ?_)
          (Set.toFinite (TF : Set _))).trans hT_card.le
        · obtain ⟨⟨r, x⟩, _, ha⟩ := Finset.mem_map.mp hp.2.1
          change Sum.inl (Sum.inl (r, x)) = p.1 at ha
          have hpu := hp.1.2.1; dsimp only [fV0]; rw [← ha] at hpu ⊢
          rw [iterEdgeSwapHom_apply, subdivHom_inl, asmHom_inl] at hpu
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu⟩)
        · obtain ⟨a₁, _, ha1⟩ := Finset.mem_map.mp h1.2.1
          obtain ⟨⟨rb₁, xb₁⟩, _, hb1⟩ := Finset.mem_map.mp h1.2.2
          obtain ⟨a₂, _, ha2⟩ := Finset.mem_map.mp h2.2.1
          obtain ⟨⟨rb₂, xb₂⟩, _, hb2⟩ := Finset.mem_map.mp h2.2.2
          change Sum.inl (Sum.inl a₁) = p₁.1 at ha1
          change Sum.inl (Sum.inl (rb₁, xb₁)) = p₁.2 at hb1
          change Sum.inl (Sum.inl a₂) = p₂.1 at ha2
          change Sum.inl (Sum.inl (rb₂, xb₂)) = p₂.2 at hb2
          rcases p₁ with ⟨p11, p12⟩; rcases p₂ with ⟨p21, p22⟩
          subst ha1; subst hb1; subst ha2; subst hb2
          dsimp only [fV0] at heq; subst heq
          have hadj1 := boxCopyUnionGraph_adj.mp
            (((swap_inl_clean hβ hdeg3 hD hβ_bound hβ_den C W).1 a₁ (rb₁, xb₁)).mp h1.1.1)
          have hadj2 := boxCopyUnionGraph_adj.mp
            (((swap_inl_clean hβ hdeg3 hD hβ_bound hβ_den C W).1 a₁ (rb₂, xb₂)).mp h2.1.1)
          have hbv1 : xb₁.1 = v := by
            have := h1.1.2.2; rwa [iterEdgeSwapHom_apply, subdivHom_inl, asmHom_inl] at this
          have hbv2 : xb₂.1 = v := by
            have := h2.1.2.2; rwa [iterEdgeSwapHom_apply, subdivHom_inl, asmHom_inl] at this
          have hc : xb₁ = xb₂ := Prod.ext (hbv1.trans hbv2.symm) (funext fun b ↦
            BoxCoord.ext (by
              have hd1 := (boxCopyGraph_adj.mp hadj1.2).2 b
              have hd2 := (boxCopyGraph_adj.mp hadj2.2).2 b
              rw [hbv1] at hd1; rw [hbv2] at hd2; linarith))
          exact Prod.ext rfl
            (congrArg (Sum.inl ∘ Sum.inl) (Prod.ext (hadj1.1.symm.trans hadj2.1) hc))
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; exact Nat.zero_le _
    have hD2_le : D₂.ncard ≤ deg * (Fintype.card (SubdivVert C W) -
        Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n)) := by
      let E_nonV0 : Set (SubdivVert C W × SubdivVert C W) :=
        {q | (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj q.1 q.2 ∧ q.1 ∉ V0Fin}
      let fD2 : SubdivVert C W × SubdivVert C W → SubdivVert C W × SubdivVert C W :=
        fun p ↦ if p.1 ∉ V0Fin then p else (p.2, p.1)
      have hf_eq : ∀ p, (p.1 ∉ V0Fin → fD2 p = p) ∧ (p.1 ∈ V0Fin → fD2 p = (p.2, p.1)) :=
        fun p ↦ ⟨fun h ↦ ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
          fun h ↦ ite_eq_right_iff.mpr fun hn ↦ absurd h hn⟩
      refine (Set.ncard_le_ncard_of_injOn fD2
        (fun p hp ↦ by
          by_cases h1 : p.1 ∈ V0Fin
          · rw [(hf_eq p).2 h1]; exact ⟨hp.1.1.symm, hp.2.resolve_left (not_not.mpr h1)⟩
          · rw [(hf_eq p).1 h1]; exact ⟨hp.1.1, h1⟩)
        (fun p₁ h1 p₂ h2 heq ↦ by
          by_cases ha1 : p₁.1 ∈ V0Fin <;> by_cases ha2 : p₂.1 ∈ V0Fin
          · rw [(hf_eq p₁).2 ha1, (hf_eq p₂).2 ha2] at heq
            exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
          · rw [(hf_eq p₁).2 ha1, (hf_eq p₂).1 ha2] at heq
            have hq := congrArg (fun q : SubdivVert C W × SubdivVert C W ↦
              swapHom hβ hdeg3 hD hβ_bound hβ_den C W q.1) heq
            dsimp only at hq; rw [h1.1.2.2, h2.1.2.1] at hq; exact absurd hq.symm huv.ne
          · rw [(hf_eq p₁).1 ha1, (hf_eq p₂).2 ha2] at heq
            have hq := congrArg (fun q : SubdivVert C W × SubdivVert C W ↦
              swapHom hβ hdeg3 hD hβ_bound hβ_den C W q.1) heq
            dsimp only at hq; rw [h1.1.2.1, h2.1.2.2] at hq; exact absurd hq huv.ne
          · rw [(hf_eq p₁).1 ha1, (hf_eq p₂).1 ha2] at heq; exact heq)
        (Set.toFinite E_nonV0)).trans
          (card_dirEdge_nonV0_le hdeg hβ hdeg3 hD hβ_bound hβ_den C W).le
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add hD1_le hD2_le))

/-- Maximum edge-preimage cardinality `P_max` across `G.edgeSet` for `swapHom`. -/
noncomputable def swapMaxPreimage [Fintype G.edgeSet]
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)) (hdeg3 : 3 ≤ deg) (hD : 0 < D_n)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι) : ℕ :=
  (Finset.univ : Finset G.edgeSet).sup fun e ↦
    (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e).card

lemma le_swapMaxPreimage [Fintype G.edgeSet]
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)) (hdeg3 : 3 ≤ deg) (hD : 0 < D_n)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι) (e : G.edgeSet) :
    (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e).card ≤
      swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W :=
  Finset.le_sup (f := fun e' : G.edgeSet ↦
    (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e').card) (Finset.mem_univ e)

lemma dvd_swapMaxPreimage [Fintype G.edgeSet]
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)) (hdeg3 : 3 ≤ deg) (hD : 0 < D_n)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (hι : 1 ≤ Fintype.card ι) (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι) :
    deg ^ 2 ∣ swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W := by
  by_cases hne : (Finset.univ : Finset G.edgeSet).Nonempty
  · obtain ⟨e₀, _, he₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset G.edgeSet) hne
      fun e ↦ (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e).card
    change swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W =
      (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e₀).card at he₀
    rw [he₀]; exact dvd_card_edgePreimage_swapHom hβ hdeg3 hD hβ_bound hβ_den C W hι e₀
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [swapMaxPreimage, hne]

lemma swapMaxPreimage_le [G.LocallyFinite] [Fintype G.edgeSet] (hdeg : ∀ u, G.degree u = deg)
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)) (hdeg3 : 3 ≤ deg) (hD : 0 < D_n)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι) :
    swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W ≤
      (K * M_n * D_n * deg ^ 2) ^ Fintype.card ι +
        deg * (Fintype.card (SubdivVert C W) -
          Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n)) :=
  Finset.sup_le fun e _ ↦ card_edgePreimage_swapHom_le hdeg hβ hdeg3 hD hβ_bound hβ_den C W e

private lemma mul_pow_sub_pow_le {K n : ℕ} (hK : 2 ≤ K) :
    K * (K ^ n - (K - 2) ^ n) ≤ 2 * n * K ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hle1 : (K - 2) ^ k ≤ K ^ k := Nat.pow_le_pow_left (Nat.sub_le K 2) k
    have hle2 : (K - 2) * (K - 2) ^ k ≤ (K - 2) * K ^ k := Nat.mul_le_mul_left _ hle1
    have hsplit : K ^ (k + 1) - (K - 2) ^ (k + 1) =
        2 * K ^ k + (K - 2) * (K ^ k - (K - 2) ^ k) := by
      have hK_eq : K = 2 + (K - 2) := by omega
      rw [pow_succ', pow_succ']
      conv_lhs => arg 1; arg 1; rw [hK_eq]
      rw [add_mul, Nat.add_sub_assoc hle2, ← Nat.mul_sub]
    have h4 : K * (K ^ (k + 1) - (K - 2) ^ (k + 1)) ≤
        K * (2 * K ^ k) + K * (K * (K ^ k - (K - 2) ^ k)) := by
      rw [hsplit, mul_add]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left K
        (Nat.mul_le_mul_right _ (Nat.sub_le K 2))) _
    exact h4.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left K ih) _).trans_eq
      (by rw [pow_succ']; ring))

private lemma mul_boxPow_sub_le (hK : 2 ≤ K) (M_n D_n deg d_ι : ℕ) :
    K * ((K * M_n * D_n * deg ^ 2) ^ d_ι - ((K - 2) * M_n * D_n * deg ^ 2) ^ d_ι) ≤
      2 * d_ι * (K * M_n * D_n * deg ^ 2) ^ d_ι := by
  have h1 : K * M_n * D_n * deg ^ 2 = K * (M_n * D_n * deg ^ 2) := by ring
  have h2 : (K - 2) * M_n * D_n * deg ^ 2 = (K - 2) * (M_n * D_n * deg ^ 2) := by ring
  rw [h1, h2, mul_pow K, mul_pow (K - 2), ← Nat.sub_mul]
  calc K * ((K ^ d_ι - (K - 2) ^ d_ι) * (M_n * D_n * deg ^ 2) ^ d_ι)
      = (K * (K ^ d_ι - (K - 2) ^ d_ι)) * (M_n * D_n * deg ^ 2) ^ d_ι := by ring
    _ ≤ (2 * d_ι * K ^ d_ι) * (M_n * D_n * deg ^ 2) ^ d_ι :=
        Nat.mul_le_mul_right _ (mul_pow_sub_pow_le hK)
    _ = 2 * d_ι * (K ^ d_ι * (M_n * D_n * deg ^ 2) ^ d_ι) := by ring

/-- `O(1 / K)` uniform bound on `swapMaxPreimage - |edgePreimage swapHom e|` for every edge `e`. -/
theorem mul_swapMaxPreimage_sub_le [G.LocallyFinite] [Fintype G.edgeSet]
    (hdeg : ∀ u, G.degree u = deg) (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (hdeg3 : 3 ≤ deg) (hK : 2 ≤ K) (hD : 0 < D_n)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (hι : 1 ≤ Fintype.card ι) (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι)
    {B_vert L_walk : ℕ} (hB : C.P_vertBound ≤ B_vert) (hL : maxStubWalkLen W ≤ L_walk)
    (e : G.edgeSet) :
    K * (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W -
        (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e).card) ≤
      extDiffConst B_vert L_walk (Fintype.card ι) deg (Fintype.card V) *
        (K * M_n * D_n * deg ^ 2) ^ Fintype.card ι := by
  have hge := card_edgePreimage_swapHom_ge hβ hdeg3 hD hβ_bound hβ_den hι C W e
  have hmax := swapMaxPreimage_le hdeg hβ hdeg3 hD hβ_bound hβ_den C W
  have hpow_le : ((K - 2) * M_n * D_n * deg ^ 2) ^ Fintype.card ι ≤
      (K * M_n * D_n * deg ^ 2) ^ Fintype.card ι :=
    Nat.pow_le_pow_left (by gcongr; exact Nat.sub_le K 2) _
  have hsub : swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W -
      (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e).card ≤
      ((K * M_n * D_n * deg ^ 2) ^ Fintype.card ι -
        ((K - 2) * M_n * D_n * deg ^ 2) ^ Fintype.card ι) +
      deg * (Fintype.card (SubdivVert C W) -
        Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n)) := by omega
  have hextra := card_swapVert_sub_V0_le hdeg (by omega : 1 ≤ K) hD hβ_bound hβ_den C W
  have hS : Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) =
      Fintype.card V * (K * M_n * D_n * deg ^ 2) ^ Fintype.card ι := by
    rw [card_V0_eq_card_V_mul hD,
      show K * M_n * (deg ^ 2 * D_n) = K * M_n * D_n * deg ^ 2 by ring]
  have hC_mono : extExtraConst C.P_vertBound (maxStubWalkLen W) (Fintype.card ι) deg ≤
      extExtraConst B_vert L_walk (Fintype.card ι) deg := by
    dsimp only [extExtraConst]; gcongr
  have hmul_extra : K * (deg * (Fintype.card (SubdivVert C W) -
      Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n))) ≤
      deg * extExtraConst B_vert L_walk (Fintype.card ι) deg * Fintype.card V *
        (K * M_n * D_n * deg ^ 2) ^ Fintype.card ι := by
    calc K * (deg * (Fintype.card (SubdivVert C W) -
            Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n)))
        = deg * (K * (Fintype.card (SubdivVert C W) -
            Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n))) := by ring
      _ ≤ deg * (extExtraConst C.P_vertBound (maxStubWalkLen W) (Fintype.card ι) deg *
            Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n)) :=
          Nat.mul_le_mul_left deg hextra
      _ ≤ deg * (extExtraConst B_vert L_walk (Fintype.card ι) deg *
            (Fintype.card V * (K * M_n * D_n * deg ^ 2) ^ Fintype.card ι)) := by
          rw [hS]; exact Nat.mul_le_mul_left deg (Nat.mul_le_mul_right _ hC_mono)
      _ = _ := by ring
  dsimp only [extDiffConst]
  calc K * (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W -
          (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e).card)
      ≤ K * ((K * M_n * D_n * deg ^ 2) ^ Fintype.card ι -
            ((K - 2) * M_n * D_n * deg ^ 2) ^ Fintype.card ι) +
          K * (deg * (Fintype.card (SubdivVert C W) -
            Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n))) := by
        rw [← mul_add]; exact Nat.mul_le_mul_left K hsub
    _ ≤ (2 * Fintype.card ι +
          deg * extExtraConst B_vert L_walk (Fintype.card ι) deg * Fintype.card V) *
          (K * M_n * D_n * deg ^ 2) ^ Fintype.card ι := by
        linarith [mul_boxPow_sub_le hK M_n D_n deg (Fintype.card ι)]

/-- Above `extKThresh`, the equalization quotient condition holds for `swapHom`. -/
theorem swapHom_quot_le_of_thresh [G.LocallyFinite] [Fintype G.edgeSet]
    (hdeg : ∀ u, G.degree u = deg) (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (hdeg3 : 3 ≤ deg) (hD : 0 < D_n)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (hι : 1 ≤ Fintype.card ι) (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι)
    {B_vert L_walk : ℕ} (hB : C.P_vertBound ≤ B_vert) (hL : maxStubWalkLen W ≤ L_walk)
    {θ : ℝ} (hK : extKThresh B_vert L_walk (Fintype.card ι) deg (Fintype.card V) θ ≤ K)
    (e : G.edgeSet) :
    (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W -
      (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e).card) / deg ^ 2 ≤
      (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e).card := by
  have hK2 : 2 ≤ K := le_trans (le_max_left _ _) hK
  have hK4ι : 4 * Fintype.card ι ≤ K :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK
  have hKC : 2 * extDiffConst B_vert L_walk (Fintype.card ι) deg (Fintype.card V) ≤ K :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hK
  set S_box := (K * M_n * D_n * deg ^ 2) ^ Fintype.card ι
  set P_e := (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e).card
  have hge := card_edgePreimage_swapHom_ge hβ hdeg3 hD hβ_bound hβ_den hι C W e
  have hS_sub : K * (S_box - P_e) ≤ 2 * Fintype.card ι * S_box :=
    (Nat.mul_le_mul_left K (Nat.sub_le_sub_left hge S_box)).trans
      (mul_boxPow_sub_le hK2 M_n D_n deg (Fintype.card ι))
  have hS_le_2Pe : S_box ≤ 2 * P_e := by
    by_cases hle : P_e ≤ S_box
    · have h1 : 2 * (K * (S_box - P_e)) ≤ K * S_box := by
        calc 2 * (K * (S_box - P_e)) ≤ 2 * (2 * Fintype.card ι * S_box) :=
              Nat.mul_le_mul_left 2 hS_sub
          _ = (4 * Fintype.card ι) * S_box := by ring
          _ ≤ K * S_box := Nat.mul_le_mul_right S_box hK4ι
      have hKP : 2 * (K * P_e) ≤ 2 * (K * S_box) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left K hle)
      have h2 : 2 * (K * (S_box - P_e)) + 2 * (K * P_e) = 2 * (K * S_box) := by
        rw [Nat.mul_sub, Nat.mul_sub]; omega
      have hK2P_le : K * (2 * P_e) = 2 * (K * P_e) := by ring
      exact Nat.le_of_mul_le_mul_left (by rw [hK2P_le]; omega) (by omega : 0 < K)
    · omega
  have hdiff := mul_swapMaxPreimage_sub_le hdeg hβ hdeg3 hK2 hD hβ_bound hβ_den hι C W hB hL e
  have hP_sub : K * (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W - P_e) ≤ K * P_e := by
    calc K * (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W - P_e)
        ≤ extDiffConst B_vert L_walk (Fintype.card ι) deg (Fintype.card V) * S_box := hdiff
      _ ≤ extDiffConst B_vert L_walk (Fintype.card ι) deg (Fintype.card V) * (2 * P_e) :=
          Nat.mul_le_mul_left _ hS_le_2Pe
      _ = (2 * extDiffConst B_vert L_walk (Fintype.card ι) deg (Fintype.card V)) * P_e := by ring
      _ ≤ K * P_e := Nat.mul_le_mul_right P_e hKC
  exact (Nat.div_le_self _ _).trans (Nat.le_of_mul_le_mul_left hP_sub (by omega : 0 < K))

end SwapPreimageBounds

section PackagedExtension

variable {V : Type u₁} {ι : Type u₂} [Fintype V] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n deg : ℕ}
  [Fintype (CopyStub G β K M_n D_n)]
  (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)) (hdeg3 : 3 ≤ deg) (hD : 0 < D_n)
  (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
  (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
  (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι) [Fintype G.edgeSet]
  (hquot : ∀ e : G.edgeSet,
    (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W -
      (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e).card) / deg ^ 2 ≤
      (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e).card)

/-- Vertex type of the preimage-equalized extension graph. -/
abbrev ExtVert : Type (max u₁ u₂) :=
  EqVert (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) deg
    (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot

/-- Preimage-equalized extension graph built from `swapGraph` and `PreimageEqualize`. -/
noncomputable abbrev extGraph : SimpleGraph (ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot) :=
  eqGraph (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) deg
    (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot

/-- `deg`-proper graph homomorphism from `extGraph` onto `G`. -/
noncomputable abbrev extHom : extGraph hβ hdeg3 hD hβ_bound hβ_den C W hquot →g G :=
  eqHom (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) deg
    (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot

/-- Extended potential on `ExtVert` corresponding to coordinate `b : ι`. -/
noncomputable def extPot (b : ι) : ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot → ℝ :=
  eqPotential (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) deg
    (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot
    (subdivPot hD hβ_bound hβ_den C W (by omega : 1 ≤ deg) b)

lemma extPot_def (b : ι) :
    extPot hβ hdeg3 hD hβ_bound hβ_den C W hquot b =
      eqPotential (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) deg
        (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot
        (subdivPot hD hβ_bound hβ_den C W (by omega : 1 ≤ deg) b) := by rfl

@[simp] lemma extPot_inl (b : ι) (w : SubdivVert C W) :
    extPot hβ hdeg3 hD hβ_bound hβ_den C W hquot b (Sum.inl w) =
      subdivPot hD hβ_bound hβ_den C W (by omega : 1 ≤ deg) b w :=
  eqPotential_inl _ _ _ _ _ w

/-- Interior unsubdivided vertices of `ExtVert` where `extHom` is locally bijective. -/
def extGoodVerts : Set (ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot) :=
  {u | ∃ (r : ι → Fin (deg ^ 2)) (x : BoxVert V ι K M_n D_n),
    u = Sum.inl (Sum.inl (Sum.inl (r, x))) ∧ x ∈ interiorVerts K M_n D_n ∧
    Sum.inl (Sum.inl (r, x)) ∉
      eqSubdivBadVerts (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) deg
        (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot}

/-- Complement of `extGoodVerts` in `ExtVert` (boundary, surgery, and gadget vertices). -/
def extBadVerts : Set (ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot) :=
  (extGoodVerts hβ hdeg3 hD hβ_bound hβ_den C W hquot)ᶜ

@[simp] lemma mem_extGoodVerts_iff {u : ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot} :
    u ∈ extGoodVerts hβ hdeg3 hD hβ_bound hβ_den C W hquot ↔
      ∃ (r : ι → Fin (deg ^ 2)) (x : BoxVert V ι K M_n D_n),
        u = Sum.inl (Sum.inl (Sum.inl (r, x))) ∧ x ∈ interiorVerts K M_n D_n ∧
        Sum.inl (Sum.inl (r, x)) ∉
          eqSubdivBadVerts (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) deg
            (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot := by rfl

@[simp] lemma mem_extBadVerts_iff {u : ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot} :
    u ∈ extBadVerts hβ hdeg3 hD hβ_bound hβ_den C W hquot ↔
      ¬ u ∈ extGoodVerts hβ hdeg3 hD hβ_bound hβ_den C W hquot := by rfl

private lemma card_V0_le_card_extVert [G.LocallyFinite] (hdeg : ∀ u, G.degree u = deg)
    (hK : 1 ≤ K) :
    Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) ≤
      Fintype.card (ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot) := by
  have h1 : Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) ≤
      Fintype.card (AsmVert C) := by
    rw [card_asmVert, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact Nat.le_add_right _ _
  have h2 : Fintype.card (AsmVert C) ≤ Fintype.card (SubdivVert C W) := by
    rw [(card_swapVert hD hβ_bound hβ_den C W hdeg hK).1]; exact Nat.le_add_right _ _
  have h3 : Fintype.card (SubdivVert C W) ≤
      Fintype.card (ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot) := by
    rw [card_eqVert (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) deg
      (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot (by omega : 1 ≤ deg)]
    exact Nat.le_add_right _ _
  exact h1.trans (h2.trans h3)

theorem extGraph_degree [G.LocallyFinite] (hdeg : ∀ u, G.degree u = deg)
    [(extGraph hβ hdeg3 hD hβ_bound hβ_den C W hquot).LocallyFinite]
    (x : ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot) :
    (extGraph hβ hdeg3 hD hβ_bound hβ_den C W hquot).degree x = deg := by
  classical
  convert eqGraph_degree (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) deg
    (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot (by omega : 2 ≤ deg)
    (fun w ↦ swapGraph_degree hβ hdeg3 hD hβ_bound hβ_den C W hdeg w) x

theorem extGraph_isRegularOfDegree [G.LocallyFinite] (hdeg : ∀ u, G.degree u = deg)
    [(extGraph hβ hdeg3 hD hβ_bound hβ_den C W hquot).LocallyFinite] :
    (extGraph hβ hdeg3 hD hβ_bound hβ_den C W hquot).IsRegularOfDegree deg :=
  fun x ↦ extGraph_degree hβ hdeg3 hD hβ_bound hβ_den C W hquot hdeg x

theorem extGraph_connected [Nonempty V] (hconn : G.Connected) (hK : 2 ≤ K) (hM : 1 ≤ M_n)
    (hβ_grad : ∀ x : V, ∃ b₁ b₂ : ι, b₁ ≠ b₂ ∧
      (∃ v₁, G.Adj x v₁ ∧ 0 < β b₁ (x, v₁)) ∧ (∃ v₂, G.Adj x v₂ ∧ β b₁ (x, v₂) < 0) ∧
      (∃ v₃, G.Adj x v₃ ∧ 0 < β b₂ (x, v₃)) ∧ (∃ v₄, G.Adj x v₄ ∧ β b₂ (x, v₄) < 0))
    (b₀ : ι) (hb₀_walk : ∀ u : V, ∃ c : G.Walk u u, walkSum (β b₀) c ≠ 0) :
    (extGraph hβ hdeg3 hD hβ_bound hβ_den C W hquot).Connected :=
  eqGraph_connected (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) deg
    (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot (by omega : 2 ≤ deg)
    (swapGraph_connected hβ hdeg3 hD hβ_bound hβ_den C W hconn hK hM hβ_grad b₀ hb₀_walk)

theorem extGraph_not_isBipartite_of_piece (p : PieceIdx K ι)
    (hnb : ¬ IsBipartiteGraph (C.P_graph p)) :
    ¬ IsBipartiteGraph (extGraph hβ hdeg3 hD hβ_bound hβ_den C W hquot) :=
  eqGraph_not_isBipartite (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) deg
    (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot (by omega : 2 ≤ deg)
    (not_isBipartiteGraph_swapGraph_of_piece C W p hnb)

theorem extHom_proper [G.LocallyFinite] (hdeg : ∀ u, G.degree u = deg)
    (hι : 1 ≤ Fintype.card ι) :
    (∀ u : V, {a : ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot |
      extHom hβ hdeg3 hD hβ_bound hβ_den C W hquot a = u}.ncard =
      swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) ∧
    Fintype.card (ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot) =
      swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W * Fintype.card V := by
  classical
  have hdvd : ∀ e : G.edgeSet, deg ^ 2 ∣
      swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W -
        (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e).card := fun e ↦
    Nat.dvd_sub (dvd_swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den hι C W)
      (dvd_card_edgePreimage_swapHom hβ hdeg3 hD hβ_bound hβ_den C W hι e)
  exact eqHom_proper_of_regular (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) deg
    (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot (by omega : 2 ≤ deg)
    (fun w ↦ swapGraph_degree hβ hdeg3 hD hβ_bound hβ_den C W hdeg w) hdeg
    (le_swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hdvd

theorem isDProperStep_extHom [Nonempty V] [G.LocallyFinite] (hdeg : ∀ u, G.degree u = deg)
    (hK : 1 ≤ K) (hM : 1 ≤ M_n) (hι : 1 ≤ Fintype.card ι) :
    IsDProperStep (extGraph hβ hdeg3 hD hβ_bound hβ_den C W hquot) G
      (extHom hβ hdeg3 hD hβ_bound hβ_den C W hquot) deg := by
  classical
  obtain ⟨hvfib, hcard⟩ := extHom_proper hβ hdeg3 hD hβ_bound hβ_den C W hquot hdeg hι
  have hdvd : ∀ e : G.edgeSet, deg ^ 2 ∣
      swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W -
        (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e).card := fun e ↦
    Nat.dvd_sub (dvd_swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den hι C W)
      (dvd_card_edgePreimage_swapHom hβ hdeg3 hD hβ_bound hβ_den C W hι e)
  have hP_pos : 1 ≤ swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W := by
    have hV0_pos : 0 < Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) := by
      rw [card_V0_eq_card_V_mul hD]
      exact Nat.mul_pos Fintype.card_pos (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos hK hM)
        (Nat.mul_pos (Nat.pow_pos (by omega : 0 < deg)) hD)))
    exact Nat.pos_of_mul_pos_right (hcard ▸ hV0_pos.trans_le
      (card_V0_le_card_extVert hβ hdeg3 hD hβ_bound hβ_den C W hquot hdeg hK))
  refine ⟨fun u v huv ↦ (extHom hβ hdeg3 hD hβ_bound hβ_den C W hquot).map_rel huv,
    fun u ↦ by
      rw [SimpleGraph.ncard_neighborSet,
        extGraph_degree hβ hdeg3 hD hβ_bound hβ_den C W hquot hdeg u],
    fun x ↦ by rw [SimpleGraph.ncard_neighborSet, hdeg x],
    swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W, hP_pos, hcard, hvfib,
    fun x y hxy ↦ eqHom_dirEdgePreimage_ncard (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) deg
      (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot (by omega : 2 ≤ deg)
      (le_swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hdvd hxy⟩

theorem extPot_mem_Icc (b : ι) (x : ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot) :
    extPot hβ hdeg3 hD hβ_bound hβ_den C W hquot b x ∈
      Set.Icc (1 / ((deg ^ 2 * D_n : ℕ) : ℝ)) ((K * M_n : ℕ) : ℝ) :=
  eqPotential_mem_Icc _ _ _ _ (subdivPot_mem_Icc hD hβ_bound hβ_den C W (by omega) b) x

theorem abs_extPot_le (b : ι) (x : ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot) :
    |extPot hβ hdeg3 hD hβ_bound hβ_den C W hquot b x| ≤ (K * M_n : ℝ) := by
  rcases extPot_mem_Icc hβ hdeg3 hD hβ_bound hβ_den C W hquot b x with ⟨hlo, hhi⟩
  have h0 : (0 : ℝ) ≤ 1 / ((deg ^ 2 * D_n : ℕ) : ℝ) := by positivity
  have hhi' : extPot hβ hdeg3 hD hβ_bound hβ_den C W hquot b x ≤ (K * M_n : ℝ) := by
    simpa only [Nat.cast_mul] using hhi
  exact abs_le.mpr ⟨by linarith, hhi'⟩

theorem abs_extPot_sub_le (hM : 2 ≤ M_n) (b : ι)
    {x y : ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot}
    (hadj : (extGraph hβ hdeg3 hD hβ_bound hβ_den C W hquot).Adj x y) :
    |extPot hβ hdeg3 hD hβ_bound hβ_den C W hquot b y -
        extPot hβ hdeg3 hD hβ_bound hβ_den C W hquot b x| ≤ (M_n : ℝ) :=
  abs_eqPotential_sub_le _ _ _ _ (by positivity)
    (fun _ _ h ↦ abs_sub_swapGraph_pot_le hβ hdeg3 hD hβ_bound hβ_den C W hM b h) hadj

theorem extGraph_adj_of_good {r : ι → Fin (deg ^ 2)} {x : BoxVert V ι K M_n D_n}
    (hx : x ∈ interiorVerts K M_n D_n)
    (hnot_bad : Sum.inl (Sum.inl (r, x)) ∉
      eqSubdivBadVerts (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) deg
        (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot)
    (v : ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot) :
    (extGraph hβ hdeg3 hD hβ_bound hβ_den C W hquot).Adj
      (Sum.inl (Sum.inl (Sum.inl (r, x)))) v ↔
      ∃ x' : BoxVert V ι K M_n D_n,
        v = Sum.inl (Sum.inl (Sum.inl (r, x'))) ∧ (boxCopyGraph G β hβ K M_n D_n).Adj x x' := by
  have hnbr := eqGraph_neighborSet_inl_of_not_mem_bad (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) deg
    (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot hnot_bad
  have hmem : (extGraph hβ hdeg3 hD hβ_bound hβ_den C W hquot).Adj
      (Sum.inl (Sum.inl (Sum.inl (r, x)))) v ↔
      v ∈ Sum.inl '' (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).neighborSet
        (Sum.inl (Sum.inl (r, x))) := by rw [← hnbr]; rfl
  rw [hmem]
  exact ⟨fun ⟨y, hy, hy_eq⟩ ↦ by
      obtain ⟨x', rfl, hadj⟩ := ((swap_inl_clean hβ hdeg3 hD hβ_bound hβ_den C W).2 r x hx y).mp hy
      exact ⟨x', hy_eq.symm, hadj⟩,
    fun ⟨x', hv, hadj⟩ ↦ ⟨Sum.inl (Sum.inl (r, x')),
      ((swap_inl_clean hβ hdeg3 hD hβ_bound hβ_den C W).2 r x hx _).mpr ⟨x', rfl, hadj⟩, hv.symm⟩⟩

theorem extGraph_good_localBij_and_grad
    {u : ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot}
    (hu : u ∉ extBadVerts hβ hdeg3 hD hβ_bound hβ_den C W hquot) :
    Set.BijOn (extHom hβ hdeg3 hD hβ_bound hβ_den C W hquot)
      ((extGraph hβ hdeg3 hD hβ_bound hβ_den C W hquot).neighborSet u)
      (G.neighborSet (extHom hβ hdeg3 hD hβ_bound hβ_den C W hquot u)) ∧
    ∀ v, (extGraph hβ hdeg3 hD hβ_bound hβ_den C W hquot).Adj u v →
      ∀ b : ι,
        extPot hβ hdeg3 hD hβ_bound hβ_den C W hquot b v -
          extPot hβ hdeg3 hD hβ_bound hβ_den C W hquot b u =
          (β b (extHom hβ hdeg3 hD hβ_bound hβ_den C W hquot u,
            extHom hβ hdeg3 hD hβ_bound hβ_den C W hquot v) : ℝ) := by
  rw [mem_extBadVerts_iff, not_not, mem_extGoodVerts_iff] at hu
  obtain ⟨r, x, rfl, hx, hnot_bad⟩ := hu
  have hu_hom : extHom hβ hdeg3 hD hβ_bound hβ_den C W hquot
      (Sum.inl (Sum.inl (Sum.inl (r, x)))) = x.1 := by simp [eqHom_inl, iterEdgeSwapHom_apply]
  have hadj_iff := extGraph_adj_of_good hβ hdeg3 hD hβ_bound hβ_den C W hquot hx hnot_bad
  refine ⟨⟨fun _ hv ↦ (extHom hβ hdeg3 hD hβ_bound hβ_den C W hquot).map_rel hv, ?_, ?_⟩, ?_⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    obtain ⟨x₁, rfl, hadj1⟩ := (hadj_iff v₁).mp hv₁
    obtain ⟨x₂, rfl, hadj2⟩ := (hadj_iff v₂).mp hv₂
    have hv1 : extHom hβ hdeg3 hD hβ_bound hβ_den C W hquot
        (Sum.inl (Sum.inl (Sum.inl (r, x₁)))) = x₁.1 := by simp [eqHom_inl, iterEdgeSwapHom_apply]
    have hv2 : extHom hβ hdeg3 hD hβ_bound hβ_den C W hquot
        (Sum.inl (Sum.inl (Sum.inl (r, x₂)))) = x₂.1 := by simp [eqHom_inl, iterEdgeSwapHom_apply]
    rw [hv1, hv2] at heq
    have hx_eq : x₁ = x₂ := Prod.ext heq (funext fun b ↦ BoxCoord.ext (by
      have d1 := (boxCopyGraph_adj.mp hadj1).2 b; have d2 := (boxCopyGraph_adj.mp hadj2).2 b
      rw [heq] at d1; linarith))
    subst hx_eq; rfl
  · intro w hw
    rw [SimpleGraph.mem_neighborSet, hu_hom] at hw
    rcases mem_interiorVerts_iff.mp hx with ⟨m, hm, hint⟩
    have huv' : G.Adj x.1 w := hw
    have hex := (boxGraph_lift_existsUnique_iff_bounds (hβ := hβ) hD dvd_rfl hβ_den huv').mpr
      (interior_lift_bounds hint hm hβ_bound huv')
    have hy_val : hex.choose.1 = w := hex.choose_spec.1.1
    have hy_adj : (boxCopyGraph G β hβ K M_n D_n).Adj x hex.choose := by
      rw [boxCopyGraph_def]; exact hex.choose_spec.1.2
    refine ⟨Sum.inl (Sum.inl (Sum.inl (r, hex.choose))), (hadj_iff _).mpr ⟨hex.choose, rfl, hy_adj⟩,
      ?_⟩
    simpa [eqHom_inl, iterEdgeSwapHom_apply] using hy_val
  · intro v huv b
    obtain ⟨x', rfl, hadj⟩ := (hadj_iff v).mp huv
    have hv_hom : extHom hβ hdeg3 hD hβ_bound hβ_den C W hquot
        (Sum.inl (Sum.inl (Sum.inl (r, x')))) = x'.1 := by simp [eqHom_inl, iterEdgeSwapHom_apply]
    rw [hu_hom, hv_hom, extPot_inl, extPot_inl, subdivPot_inl, subdivPot_inl]
    exact asmPot_inl_sub (by omega : 1 ≤ deg) hD C b r hadj

private lemma card_nonInt_V0_le (hK : 1 ≤ K) (S : Finset (BoxVert V ι K M_n D_n))
    (hS : ∀ x ∈ S, x ∉ interiorVerts K M_n D_n) :
    K * ((deg ^ 2) ^ Fintype.card ι * S.card) ≤
      (2 * Fintype.card ι + 4 * (Fintype.card ι).choose 2) *
        Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) := by
  classical
  have hsdiff : S.card ≤ (oneTightVerts (V := V) (ι := ι) K M_n D_n).card +
      (geTwoTightVerts (V := V) (ι := ι) K M_n D_n).card := by
    refine (Finset.card_le_card (t := oneTightVerts K M_n D_n ∪ geTwoTightVerts K M_n D_n)
      fun x hx ↦ ?_).trans (Finset.card_union_le _ _)
    have hnx := hS x hx
    have hmem : x ∈ ((interiorVerts (V := V) (ι := ι) K M_n D_n).disjUnion
        (oneTightVerts K M_n D_n) (interiorVerts_disjoint_oneTightVerts K M_n D_n)).disjUnion
        (geTwoTightVerts K M_n D_n) (interior_oneTight_disjoint_geTwoTight K M_n D_n) := by
      rw [disjUnion_tightVerts_eq_univ]; exact Finset.mem_univ _
    rcases Finset.mem_disjUnion.mp hmem with h1 | h2
    · rcases Finset.mem_disjUnion.mp h1 with h3 | h4
      · exact False.elim (hnx h3)
      · exact Finset.mem_union_left _ h4
    · exact Finset.mem_union_right _ h2
  have h1 := card_oneTightVerts_le_nat (V := V) (ι := ι) K M_n D_n
  have h2 : K * (geTwoTightVerts (V := V) (ι := ι) K M_n D_n).card ≤
      4 * (Fintype.card ι).choose 2 * Fintype.card (BoxVert V ι K M_n D_n) :=
    (Nat.mul_le_mul_right _ (by nlinarith : K ≤
      K ^ 2)).trans (card_geTwoTightVerts_le_nat K M_n D_n)
  have hR : Fintype.card (ι → Fin (deg ^ 2)) = (deg ^ 2) ^ Fintype.card ι := by simp
  have hV0_card : Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) =
      (deg ^ 2) ^ Fintype.card ι * Fintype.card (BoxVert V ι K M_n D_n) := by
    rw [Fintype.card_prod, hR]
  calc K * ((deg ^ 2) ^ Fintype.card ι * S.card)
      = (deg ^ 2) ^ Fintype.card ι * (K * S.card) := by ring
    _ ≤ (deg ^ 2) ^ Fintype.card ι * (K * (oneTightVerts (V := V) (ι := ι) K M_n D_n).card +
          K * (geTwoTightVerts (V := V) (ι := ι) K M_n D_n).card) := by
        rw [← mul_add]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left K hsdiff)
    _ ≤ (deg ^ 2) ^ Fintype.card ι * ((2 * Fintype.card ι + 4 * (Fintype.card ι).choose 2) *
          Fintype.card (BoxVert V ι K M_n D_n)) := by refine Nat.mul_le_mul_left _ ?_; linarith
    _ = _ := by rw [hV0_card]; ring

private lemma card_eqIdx_le_V0_nat [G.LocallyFinite] (hdeg : ∀ u, G.degree u = deg)
    (hK : 2 ≤ K) (hι : 1 ≤ Fintype.card ι)
    {B_vert L_walk : ℕ} (hB : C.P_vertBound ≤ B_vert) (hL : maxStubWalkLen W ≤ L_walk) :
    K * Fintype.card (EqIdx (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) deg
        (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot) ≤
      deg * extDiffConst B_vert L_walk (Fintype.card ι) deg (Fintype.card V) *
        Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) := by
  have hG_edges : Fintype.card G.edgeSet ≤ deg * Fintype.card V := by
    have hout : ∀ z : Sym2 V, s((Quot.out z).1, (Quot.out z).2) = z := fun z ↦
      Quot.out_eq (z : Quot (Sym2.Rel V))
    let f : G.edgeSet → Σ v : V, G.neighborSet v := fun e ↦
      ⟨(Quot.out e.1).1, ⟨(Quot.out e.1).2, by
        have h := e.2; change s((Quot.out e.1).1, (Quot.out e.1).2) ∈ G.edgeSet
        rwa [hout e.1]⟩⟩
    have hf : Function.Injective f := fun e₁ e₂ h ↦ by
      have hfst : (Quot.out e₁.1).1 = (Quot.out e₂.1).1 := congrArg Sigma.fst h
      have hsnd : (Quot.out e₁.1).2 = (Quot.out e₂.1).2 := by
        have hval : ∀ {a b : V} {sa : G.neighborSet a} {sb : G.neighborSet b},
            a = b → sa ≍ sb → sa.1 = sb.1 := by rintro a _ sa sb rfl h'; cases eq_of_heq h'; rfl
        exact hval hfst (Sigma.ext_iff.mp h).2
      exact Subtype.ext (by
        rw [← hout e₁.1, ← hout e₂.1]
        exact congrArg (fun p : V × V ↦ s(p.1, p.2)) (Prod.ext hfst hsnd))
    calc Fintype.card G.edgeSet ≤ Fintype.card (Σ v : V, G.neighborSet v) :=
          Fintype.card_le_of_injective f hf
      _ = ∑ v : V, Fintype.card (G.neighborSet v) := Fintype.card_sigma
      _ = ∑ _v : V, deg := Finset.sum_congr rfl fun v _ ↦ by
          rw [SimpleGraph.card_neighborSet_eq_degree, hdeg v]
      _ = deg * Fintype.card V := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  classical
  have hle := (card_eqIdx_le (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) deg
    (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot (by omega : 1 ≤ deg)).trans
    (Nat.div_le_self _ _)
  have hsum : K * ∑ e : G.edgeSet, (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W -
        (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e).card) ≤
      Fintype.card G.edgeSet * (extDiffConst B_vert L_walk (Fintype.card ι) deg (Fintype.card V) *
        (K * M_n * D_n * deg ^ 2) ^ Fintype.card ι) := by
    rw [Finset.mul_sum]
    calc ∑ e : G.edgeSet, K * (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W -
            (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e).card)
        ≤ ∑ _e : G.edgeSet, (extDiffConst B_vert L_walk (Fintype.card ι) deg (Fintype.card V) *
            (K * M_n * D_n * deg ^ 2) ^ Fintype.card ι) := Finset.sum_le_sum fun e _ ↦
          mul_swapMaxPreimage_sub_le hdeg hβ hdeg3 hK hD hβ_bound hβ_den hι C W hB hL e
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hS : Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) =
      Fintype.card V * (K * M_n * D_n * deg ^ 2) ^ Fintype.card ι := by
    rw [card_V0_eq_card_V_mul hD,
      show K * M_n * (deg ^ 2 * D_n) = K * M_n * D_n * deg ^ 2 by ring]
  calc K * Fintype.card (EqIdx (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) deg
          (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot)
      ≤ K * ∑ e : G.edgeSet, (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W -
          (edgePreimage (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) e).card) :=
        Nat.mul_le_mul_left K hle
    _ ≤ (deg * Fintype.card V) * (extDiffConst B_vert L_walk (Fintype.card ι) deg (Fintype.card V) *
          (K * M_n * D_n * deg ^ 2) ^ Fintype.card ι) :=
        hsum.trans (Nat.mul_le_mul_right _ hG_edges)
    _ = _ := by rw [hS]; ring

private lemma card_gadVert_one (hdeg3 : 3 ≤ deg) :
    Fintype.card (GadVert deg 1) = 2 * deg := by
  change Fintype.card (Unit ⊕ Unit ⊕ (Fin (2 * 1) × Fin (deg - 1))) = 2 * deg
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  omega

private lemma card_extBadVerts_cov_sets :
    let S_inr : Set (ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot) := Set.range Sum.inr
    let S_nonV0 : Set (ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot) :=
      Sum.inl '' {w : SubdivVert C W | ¬ ∃ rx, w = Sum.inl (Sum.inl rx)}
    let S_nonInt : Set (ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot) :=
      (fun rx ↦ Sum.inl (Sum.inl (Sum.inl rx))) ''
        {rx : (ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n | rx.2 ∉ interiorVerts K M_n D_n}
    let S_eqBad : Set (ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot) :=
      Sum.inl '' eqSubdivBadVerts (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) deg
        (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot
    extBadVerts hβ hdeg3 hD hβ_bound hβ_den C W hquot ⊆
      S_inr ∪ S_nonV0 ∪ S_nonInt ∪ S_eqBad := by
  intro S_inr S_nonV0 S_nonInt S_eqBad u hu
  rw [mem_extBadVerts_iff, mem_extGoodVerts_iff] at hu
  rcases u with ((⟨r, x⟩ | a) | b) | p
  · by_cases hx : x ∈ interiorVerts K M_n D_n
    · by_cases hbw : Sum.inl (Sum.inl (r, x)) ∈
          eqSubdivBadVerts (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) deg
            (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot
      · exact Or.inr ⟨_, hbw, rfl⟩
      · exact False.elim (hu ⟨r, x, rfl, hx, hbw⟩)
    · exact Or.inl (Or.inr ⟨(r, x), hx, rfl⟩)
  · exact Or.inl (Or.inl (Or.inr ⟨Sum.inl (Sum.inr a),
      (fun h ↦ by rcases h with ⟨_, h⟩; cases h), rfl⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨Sum.inr b,
      (fun h ↦ by rcases h with ⟨_, h⟩; cases h), rfl⟩))
  · exact Or.inl (Or.inl (Or.inl ⟨p, rfl⟩))

theorem card_extBadVerts_le_nat [G.LocallyFinite] (hdeg : ∀ u, G.degree u = deg)
    (hK : 2 ≤ K) (hι : 1 ≤ Fintype.card ι)
    {B_vert L_walk : ℕ} (hB : C.P_vertBound ≤ B_vert) (hL : maxStubWalkLen W ≤ L_walk) :
    K * (extBadVerts hβ hdeg3 hD hβ_bound hβ_den C W hquot).ncard ≤
      extBadConst B_vert L_walk (Fintype.card ι) deg (Fintype.card V) *
        Fintype.card (ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot) := by
  classical
  let EIdx := EqIdx (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) deg
    (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot
  let S_inr : Set (ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot) := Set.range Sum.inr
  let S_nonV0 : Set (ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot) :=
    Sum.inl '' {w : SubdivVert C W | ¬ ∃ rx, w = Sum.inl (Sum.inl rx)}
  let S_nonInt : Set (ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot) :=
    (fun rx ↦ Sum.inl (Sum.inl (Sum.inl rx))) ''
      {rx : (ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n | rx.2 ∉ interiorVerts K M_n D_n}
  let S_eqBad : Set (ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot) :=
    Sum.inl '' eqSubdivBadVerts (swapHom hβ hdeg3 hD hβ_bound hβ_den C W) deg
      (swapMaxPreimage hβ hdeg3 hD hβ_bound hβ_den C W) hquot
  have hcov : extBadVerts hβ hdeg3 hD hβ_bound hβ_den C W hquot ⊆
      S_inr ∪ S_nonV0 ∪ S_nonInt ∪ S_eqBad :=
    card_extBadVerts_cov_sets hβ hdeg3 hD hβ_bound hβ_den C W hquot
  have hS_inr : S_inr.ncard ≤ 2 * deg * Fintype.card EIdx := by
    have hle : S_inr.ncard ≤ Fintype.card (Σ _ : EIdx, GadVert deg 1) := by
      dsimp only [S_inr]
      rw [← Set.image_univ]
      exact (Set.ncard_image_le (Set.toFinite _)).trans_eq
        (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
    refine hle.trans_eq ?_
    rw [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      card_gadVert_one hdeg3, mul_comm]
  have hS_nonV0 : S_nonV0.ncard ≤ Fintype.card (SubdivVert C W) -
      Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) := by
    let V0Fin : Finset (SubdivVert C W) :=
      Finset.univ.map ⟨Sum.inl ∘ Sum.inl, Sum.inl_injective.comp Sum.inl_injective⟩
    have hsub : {w : SubdivVert C W | ¬ ∃ rx, w = Sum.inl (Sum.inl rx)} =
        ((Finset.univ \ V0Fin : Finset (SubdivVert C W)) : Set _) := by
      ext w
      rw [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_map]
      exact ⟨fun hw ↦ ⟨Finset.mem_univ _, fun ⟨_, _, ha⟩ ↦ hw ⟨_, ha.symm⟩⟩,
        fun ⟨_, hn⟩ ⟨rx, hrx⟩ ↦ hn ⟨rx, Finset.mem_univ _, hrx.symm⟩⟩
    calc S_nonV0.ncard
        ≤ ({w : SubdivVert C W | ¬ ∃ rx, w = Sum.inl (Sum.inl rx)}).ncard :=
          Set.ncard_image_le (Set.toFinite _)
      _ = (Finset.univ \ V0Fin).card := by rw [hsub, Set.ncard_coe_finset]
      _ = Fintype.card (SubdivVert C W) -
            Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) :=
          card_subdivVert_sdiff_V0 C W
  have hS_nonInt : K * S_nonInt.ncard ≤
      (2 * Fintype.card ι + 4 * (Fintype.card ι).choose 2) *
        Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) := by
    let S_boxNonInt : Finset (BoxVert V ι K M_n D_n) :=
      Finset.univ.filter fun x ↦ x ∉ interiorVerts K M_n D_n
    have hsub : {rx : (ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n |
        rx.2 ∉ interiorVerts K M_n D_n} =
        (((Finset.univ : Finset (ι → Fin (deg ^ 2))) ×ˢ S_boxNonInt : Finset _) : Set _) := by
      ext rx
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_product, Finset.mem_univ,
        Finset.mem_filter, true_and, S_boxNonInt]
    have hle : S_nonInt.ncard ≤ (deg ^ 2) ^ Fintype.card ι * S_boxNonInt.card := by
      refine (Set.ncard_image_le (Set.toFinite _)).trans_eq ?_
      rw [hsub, Set.ncard_coe_finset, Finset.card_product, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin]
    exact (Nat.mul_le_mul_left K hle).trans (card_nonInt_V0_le (by omega : 1 ≤ K) S_boxNonInt
      fun _ hx ↦ (Finset.mem_filter.mp hx).2)
  have hS_eqBad : S_eqBad.ncard ≤ 2 * Fintype.card EIdx :=
    (Set.ncard_image_le (Set.toFinite _)).trans (eqSubdivBadVerts_ncard_le _ _ _ _)
  have hextra := card_swapVert_sub_V0_le hdeg (by omega : 1 ≤ K) hD hβ_bound hβ_den C W
  have hC_mono : extExtraConst C.P_vertBound (maxStubWalkLen W) (Fintype.card ι) deg ≤
      extExtraConst B_vert L_walk (Fintype.card ι) deg := by dsimp only [extExtraConst]; gcongr
  have hextra' : K * S_nonV0.ncard ≤ extExtraConst B_vert L_walk (Fintype.card ι) deg *
      Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) :=
    (Nat.mul_le_mul_left K hS_nonV0).trans (hextra.trans (Nat.mul_le_mul_right _ hC_mono))
  have hEIdx := card_eqIdx_le_V0_nat hβ hdeg3 hD hβ_bound hβ_den C W hquot hdeg hK hι hB hL
  have hgad_sum : K * (S_inr.ncard + S_eqBad.ncard) ≤
      (2 * deg + 2) * (deg * extDiffConst B_vert L_walk (Fintype.card ι) deg (Fintype.card V)) *
        Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) := by
    calc K * (S_inr.ncard + S_eqBad.ncard)
        ≤ K * ((2 * deg + 2) * Fintype.card EIdx) := Nat.mul_le_mul_left K (by linarith)
      _ = (2 * deg + 2) * (K * Fintype.card EIdx) := by ring
      _ ≤ (2 * deg + 2) * (deg * extDiffConst B_vert L_walk (Fintype.card ι) deg (Fintype.card V) *
            Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n)) :=
          Nat.mul_le_mul_left _ hEIdx
      _ = _ := by ring
  have hbad_le : (extBadVerts hβ hdeg3 hD hβ_bound hβ_den C W hquot).ncard ≤
      S_nonV0.ncard + S_nonInt.ncard + (S_inr.ncard + S_eqBad.ncard) := by
    have h1 := Set.ncard_le_ncard hcov (Set.toFinite _)
    have u1 := Set.ncard_union_le (S_inr ∪ S_nonV0 ∪ S_nonInt) S_eqBad
    have u2 := Set.ncard_union_le (S_inr ∪ S_nonV0) S_nonInt
    have u3 := Set.ncard_union_le S_inr S_nonV0
    omega
  dsimp only [extBadConst]
  calc K * (extBadVerts hβ hdeg3 hD hβ_bound hβ_den C W hquot).ncard
      ≤ K * S_nonV0.ncard + K * S_nonInt.ncard + K * (S_inr.ncard + S_eqBad.ncard) := by
        linarith [Nat.mul_le_mul_left K hbad_le]
    _ ≤ (extExtraConst B_vert L_walk (Fintype.card ι) deg +
          (2 * Fintype.card ι + 4 * (Fintype.card ι).choose 2) +
          (2 * deg + 2) *
            (deg * extDiffConst B_vert L_walk (Fintype.card ι) deg (Fintype.card V))) *
          Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) := by linarith
    _ ≤ _ := Nat.mul_le_mul_left _
          (card_V0_le_card_extVert hβ hdeg3 hD hβ_bound hβ_den C W hquot hdeg (by omega : 1 ≤ K))

theorem extBadVerts_ratio_lt [Nonempty V] [G.LocallyFinite] (hdeg : ∀ u, G.degree u = deg)
    (hM : 1 ≤ M_n) (hι : 1 ≤ Fintype.card ι)
    {B_vert L_walk : ℕ} (hB : C.P_vertBound ≤ B_vert) (hL : maxStubWalkLen W ≤ L_walk)
    {θ : ℝ} (hθ : 0 < θ)
    (hK : extKThresh B_vert L_walk (Fintype.card ι) deg (Fintype.card V) θ ≤ K) :
    ((extBadVerts hβ hdeg3 hD hβ_bound hβ_den C W hquot).ncard : ℝ) /
      (Fintype.card (ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot) : ℝ) < θ := by
  have hK2 : 2 ≤ K := le_trans (le_max_left _ _) hK
  have hK_θ : (extBadConst B_vert L_walk (Fintype.card ι) deg (Fintype.card V) : ℝ) / θ < K := by
    have hfl : (extBadConst B_vert L_walk (Fintype.card ι) deg (Fintype.card V) : ℝ) / θ <
        ((Nat.floor ((extBadConst B_vert L_walk (Fintype.card ι) deg (Fintype.card V) : ℝ) / θ) +
          1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
    have hle : Nat.floor ((extBadConst B_vert L_walk (Fintype.card ι) deg (Fintype.card V) : ℝ) /
        θ) + 1 ≤ K :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hK))
    exact hfl.trans_le (by exact_mod_cast hle)
  have hV0_pos : 0 < Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) := by
    rw [card_V0_eq_card_V_mul hD]
    exact Nat.mul_pos Fintype.card_pos (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by omega : 0 < K) hM)
      (Nat.mul_pos (Nat.pow_pos (by omega : 0 < deg)) hD)))
  have hExt_pos : (0 : ℝ) < Fintype.card (ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot) := by
    exact_mod_cast hV0_pos.trans_le
      (card_V0_le_card_extVert hβ hdeg3 hD hβ_bound hβ_den C W hquot hdeg (by omega : 1 ≤ K))
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hnat := card_extBadVerts_le_nat hβ hdeg3 hD hβ_bound hβ_den C W hquot hdeg hK2 hι hB hL
  have hreal : ((extBadVerts hβ hdeg3 hD hβ_bound hβ_den C W hquot).ncard : ℝ) /
      Fintype.card (ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot) ≤
      (extBadConst B_vert L_walk (Fintype.card ι) deg (Fintype.card V) : ℝ) / K := by
    rw [div_le_div_iff₀ hExt_pos hK_pos, mul_comm]; exact_mod_cast hnat
  exact hreal.trans_lt ((div_lt_iff₀ hK_pos).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hθ).mp hK_θ))

theorem two_mul_card_le_card_extVert [G.LocallyFinite] (hdeg : ∀ u, G.degree u = deg)
    (hK : 2 ≤ K) (hM : 1 ≤ M_n) (hι : 1 ≤ Fintype.card ι) :
    2 * Fintype.card V ≤ Fintype.card (ExtVert hβ hdeg3 hD hβ_bound hβ_den C W hquot) := by
  have hbase : 2 ≤ (K * M_n * (deg ^ 2 * D_n)) ^ Fintype.card ι := by
    have h1 : 2 ≤ K * M_n * (deg ^ 2 * D_n) :=
      (hK.trans (Nat.le_mul_of_pos_right K hM)).trans
        (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.one_le_pow 2 deg (by omega)) hD))
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ Fintype.card ι := Nat.pow_le_pow_right (by norm_num) hι
      _ ≤ _ := Nat.pow_le_pow_left h1 _
  have hV0 : 2 * Fintype.card V ≤ Fintype.card ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) := by
    rw [card_V0_eq_card_V_mul hD, mul_comm]
    exact Nat.mul_le_mul_left (Fintype.card V) hbase
  exact hV0.trans
    (card_V0_le_card_extVert hβ hdeg3 hD hβ_bound hβ_den C W hquot hdeg (by omega : 1 ≤ K))

end PackagedExtension

end Papers.arxiv_2512_17071
