module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferenc Bencs, Guus Regts, "Improved bounds
   on the zeros of the chromatic polynomial of graphs and claw-free graphs", arXiv:2505.04366
   (v2), https://arxiv.org/abs/2505.04366v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2505_04366.BCFContraction
public import Papers.arxiv_2505_04366.TreeGenerating

/-!
# Extremal Large-Tree Bound and Zero-Free Disks for Subcubic Graphs

Formalization of Eq. `(4.2)` ($t_{\Delta, g, i}(b)$) and the $\Delta \le 2$ zero-free disk lemma
supporting Section 4 of Ferenc Bencs and Guus Regts,
*Improved bounds on the zeros of the chromatic polynomial of graphs and claw-free graphs*
(`arXiv:2505.04366v2`, `SubmissionCTrervision.tex`).

## Main declarations

- **Extremal large-tree generating bound $t_{\Delta, g, i}(b)$**:
  `maxLargeRootedTreeGenFun`, `maxLargeRootedTreeGenFun_nonneg`, `le_maxLargeRootedTreeGenFun`,
  `maxLargeRootedTreeGenFun_le_exp_mul_pow`, `maxLargeRootedTreeGenFun_le_pow_sub_one`,
  `maxLargeRootedTreeGenFun_zero_right`, `maxLargeRootedTreeGenFun_mono_deg`,
  `maxLargeRootedTreeGenFun_congr_treeGenArg`, `treeGenArg_le_at_div`, `exists_Ioc_treeGenArg_eq`.
- **Subcubic / $\Delta \le 2$ zero-free disk**:
  `forestPolynomial_eq_of_connected_regular_two`,
  `forestPolynomial_aeval_ne_zero_of_maxDegree_le_two`.

## Source correspondence

- Eq. `(4.2)` ($t_{\Delta, g, i}(b)$): `maxLargeRootedTreeGenFun`, `le_maxLargeRootedTreeGenFun`,
  `maxLargeRootedTreeGenFun_le_exp_mul_pow`, `maxLargeRootedTreeGenFun_le_pow_sub_one`.
- $\Delta = 2$ base case of `\label{thm:main general}`:
  `forestPolynomial_aeval_ne_zero_of_maxDegree_le_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_04366

open SimpleGraph

/-! ### 1. Extremal Large-Tree Generating Bound $t_{\Delta, g, i}(b)$ -/

section MaxLargeTreeGenFun

/-- Extremal supremum $t_{\Delta, g, i}(b)$ of the $(g - 2)$-large rooted tree generating function
$T_{G, v; g - 2}(x(\Delta, b))$ over all finite graphs $G$ with `G.maxDegree ≤ Δ`,
`(g : ℕ∞) ≤ G.egirth`, `G.degree v ≤ Δ - 1`, and `G.degree v ≤ i`. -/
noncomputable def maxLargeRootedTreeGenFun (Δ g i : ℕ) (b : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (v : Fin n),
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    G.maxDegree ≤ Δ ∧ (g : ℕ∞) ≤ G.egirth ∧ G.degree v ≤ Δ - 1 ∧ G.degree v ≤ i ∧
      r = largeRootedTreeGenFun G v (g - 2) (treeGenArg Δ b)}

theorem maxLargeRootedTreeGenFun_def (Δ g i : ℕ) (b : ℝ) :
    maxLargeRootedTreeGenFun Δ g i b =
      sSup {r : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (v : Fin n),
        let _ : DecidableRel G.Adj := Classical.decRel G.Adj
        G.maxDegree ≤ Δ ∧ (g : ℕ∞) ≤ G.egirth ∧ G.degree v ≤ Δ - 1 ∧ G.degree v ≤ i ∧
          r = largeRootedTreeGenFun G v (g - 2) (treeGenArg Δ b)} := by rfl

private def largeTreeSet (Δ g i : ℕ) (b : ℝ) : Set ℝ :=
  {r : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (v : Fin n),
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    G.maxDegree ≤ Δ ∧ (g : ℕ∞) ≤ G.egirth ∧ G.degree v ≤ Δ - 1 ∧ G.degree v ≤ i ∧
      r = largeRootedTreeGenFun G v (g - 2) (treeGenArg Δ b)}

private lemma bot_mem_largeTreeSet (Δ g i : ℕ) (b : ℝ) :
    largeRootedTreeGenFun (⊥ : SimpleGraph (Fin 1)) 0 (g - 2) (treeGenArg Δ b) ∈
      largeTreeSet Δ g i b := by
  refine ⟨1, ⊥, 0, ?_⟩
  let _ : DecidableRel (⊥ : SimpleGraph (Fin 1)).Adj := Classical.decRel _
  have hdeg : ∀ u : Fin 1, (⊥ : SimpleGraph (Fin 1)).degree u = 0 := fun u ↦ by
    rw [← (⊥ : SimpleGraph (Fin 1)).ncard_neighborSet]; simp
  exact ⟨maxDegree_le_of_forall_degree_le _ Δ fun u ↦ (hdeg u).le.trans (Nat.zero_le _),
    by simp, (hdeg 0).le.trans (Nat.zero_le _), (hdeg 0).le.trans (Nat.zero_le _), rfl⟩

private lemma largeTreeSet_nonempty (Δ g i : ℕ) (b : ℝ) : (largeTreeSet Δ g i b).Nonempty :=
  ⟨_, bot_mem_largeTreeSet Δ g i b⟩

private lemma zero_mem_largeTreeSet (Δ : ℕ) {g : ℕ} (hg : 3 ≤ g) (i : ℕ) (b : ℝ) :
    (0 : ℝ) ∈ largeTreeSet Δ g i b := by
  have hzero : largeRootedTreeGenFun (⊥ : SimpleGraph (Fin 1)) 0 (g - 2) (treeGenArg Δ b) = 0 :=
    largeRootedTreeGenFun_eq_zero_of_forall_not_adj (G := (⊥ : SimpleGraph (Fin 1))) (v := 0)
      (by simp) (by omega) _
  exact hzero ▸ bot_mem_largeTreeSet Δ g i b

private lemma bddAbove_largeTreeSet {Δ : ℕ} (hΔ : 2 ≤ Δ) (g i : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    BddAbove (largeTreeSet Δ g i b) := by
  refine ⟨Real.exp b * (b / (1 + b / (Δ - 1 : ℝ))) ^ (g - 2), ?_⟩
  rintro r ⟨n, G, v, hmax, _, hv1, _, rfl⟩
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [treeGenArg_def]
  exact largeRootedTreeGenFun_le G hΔ hmax hv1 (g - 2) hb

/-- Nonnegativity of `maxLargeRootedTreeGenFun` for `2 ≤ Δ`, `3 ≤ g`, and `0 ≤ b`. -/
theorem maxLargeRootedTreeGenFun_nonneg {Δ g : ℕ} (hΔ : 2 ≤ Δ) (hg : 3 ≤ g) (i : ℕ)
    {b : ℝ} (hb : 0 ≤ b) : 0 ≤ maxLargeRootedTreeGenFun Δ g i b :=
  le_csSup (bddAbove_largeTreeSet hΔ g i hb) (zero_mem_largeTreeSet Δ hg i b)

/-- Universe-polymorphic upper bound: for any finite graph `G` with `G.maxDegree ≤ Δ`,
`(g : ℕ∞) ≤ G.egirth`, `G.degree v ≤ Δ - 1`, and `G.degree v ≤ i`, the `(g - 2)`-large rooted tree
generating function at `v` is at most `maxLargeRootedTreeGenFun Δ g i b`. -/
theorem le_maxLargeRootedTreeGenFun {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ g i : ℕ} (hΔ : 2 ≤ Δ) {b : ℝ} (hb : 0 ≤ b)
    (hmax : G.maxDegree ≤ Δ) (hegirth : (g : ℕ∞) ≤ G.egirth) {v : V}
    (hv1 : G.degree v ≤ Δ - 1) (hv2 : G.degree v ≤ i) :
    largeRootedTreeGenFun G v (g - 2) (treeGenArg Δ b) ≤ maxLargeRootedTreeGenFun Δ g i b := by
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let G' : SimpleGraph (Fin n) := G.comap e.symm
  let iso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by
        change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b
        simp }
  refine le_csSup (bddAbove_largeTreeSet hΔ g i hb) ⟨n, G', e v, ?_⟩
  let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
  have hdeg_eq : ∀ u : V, G'.degree (e u) = G.degree u := fun u ↦ by
    rw [← G'.ncard_neighborSet, ← G.ncard_neighborSet]
    have himg : G'.neighborSet (e u) = e '' G.neighborSet u := by
      ext w; simp only [mem_neighborSet, Set.mem_image]
      refine ⟨fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩,
        fun ⟨z, hz, hzw⟩ ↦ hzw ▸ iso.map_adj_iff.mpr hz⟩
      change G.Adj (e.symm (e u)) (e.symm w) at hw
      rwa [e.symm_apply_apply] at hw
    rw [himg, Set.ncard_image_of_injective _ e.injective]
  have hmax' : G'.maxDegree ≤ Δ := maxDegree_le_of_forall_degree_le _ Δ fun w ↦ by
    obtain ⟨u, rfl⟩ : ∃ u, e u = w := ⟨e.symm w, e.apply_symm_apply w⟩
    exact (hdeg_eq u).le.trans ((G.degree_le_maxDegree u).trans hmax)
  exact ⟨hmax', iso.egirth_eq ▸ hegirth, (hdeg_eq v).le.trans hv1, (hdeg_eq v).le.trans hv2,
    iso_largeRootedTreeGenFun_eq iso v (g - 2) (treeGenArg Δ b)⟩

/-- Exponential-decay upper bound on `maxLargeRootedTreeGenFun`: for `2 ≤ Δ` and `0 ≤ b`,
$t_{\Delta, g, i}(b) \le \exp(b) (b / (1 + b / (\Delta - 1)))^{g - 2}$. -/
theorem maxLargeRootedTreeGenFun_le_exp_mul_pow {Δ : ℕ} (hΔ : 2 ≤ Δ) (g i : ℕ) {b : ℝ}
    (hb : 0 ≤ b) :
    maxLargeRootedTreeGenFun Δ g i b ≤
      Real.exp b * (b / (1 + b / (Δ - 1 : ℝ))) ^ (g - 2) := by
  refine csSup_le (largeTreeSet_nonempty Δ g i b) ?_
  rintro r ⟨n, G, v, hmax, _, hv1, _, rfl⟩
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [treeGenArg_def]
  exact largeRootedTreeGenFun_le G hΔ hmax hv1 (g - 2) hb

/-- Degree-dependent polynomial upper bound on `maxLargeRootedTreeGenFun`: for `2 ≤ Δ`, `3 ≤ g`,
and `0 ≤ b`, $t_{\Delta, g, i}(b) \le (1 + b / (\Delta - 1))^i - 1$. -/
theorem maxLargeRootedTreeGenFun_le_pow_sub_one {Δ g : ℕ} (hΔ : 2 ≤ Δ) (hg : 3 ≤ g) (i : ℕ)
    {b : ℝ} (hb : 0 ≤ b) :
    maxLargeRootedTreeGenFun Δ g i b ≤ (1 + b / (Δ - 1 : ℝ)) ^ i - 1 := by
  have hΔpos : (0 : ℝ) < (Δ - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  have hf1 : 1 ≤ 1 + b / (Δ - 1 : ℝ) := le_add_of_nonneg_right (div_nonneg hb hΔpos.le)
  have hx : 0 ≤ treeGenArg Δ b := by
    rw [treeGenArg_eq_div_pow hΔ hb]
    exact div_nonneg hb (mul_nonneg hΔpos.le (pow_nonneg (zero_le_one.trans hf1) _))
  refine csSup_le (largeTreeSet_nonempty Δ g i b) ?_
  rintro r ⟨n, G, v, hmax, _, hv1, hv2, rfl⟩
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  calc largeRootedTreeGenFun G v (g - 2) (treeGenArg Δ b)
      ≤ rootedTreeGenFun G v (treeGenArg Δ b) - 1 :=
        largeRootedTreeGenFun_le_rootedTreeGenFun_sub_one G v (by omega) hx
    _ ≤ (1 + b / (Δ - 1 : ℝ)) ^ G.degree v - 1 :=
        sub_le_sub_right (by rw [treeGenArg_def]; exact rootedTreeGenFun_le G hΔ hmax hv1 hb) 1
    _ ≤ (1 + b / (Δ - 1 : ℝ)) ^ i - 1 :=
        sub_le_sub_right (pow_le_pow_right₀ hf1 hv2) 1

/-- At root-degree bound `i = 0`, `maxLargeRootedTreeGenFun Δ g 0 b = 0` for `3 ≤ g`. -/
@[simp]
theorem maxLargeRootedTreeGenFun_zero_right (Δ : ℕ) {g : ℕ} (hg : 3 ≤ g) (b : ℝ) :
    maxLargeRootedTreeGenFun Δ g 0 b = 0 := by
  have hset : largeTreeSet Δ g 0 b = {0} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (zero_mem_largeTreeSet Δ hg 0 b))
    rintro r ⟨n, G, v, _, _, _, hv2, rfl⟩
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    have hiso : ∀ w, ¬ G.Adj v w := fun w hw ↦ by
      have hnc : (G.neighborSet v).ncard = 0 := by
        rw [G.ncard_neighborSet]; exact Nat.le_zero.mp hv2
      have hemp : G.neighborSet v = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hnc
      exact Set.notMem_empty w (hemp ▸ hw)
    exact Set.mem_singleton_iff.mpr
      (largeRootedTreeGenFun_eq_zero_of_forall_not_adj hiso (by omega) _)
  change sSup (largeTreeSet Δ g 0 b) = 0
  rw [hset, csSup_singleton]

/-- Monotonicity of `maxLargeRootedTreeGenFun` in the root-degree bound `i`. -/
theorem maxLargeRootedTreeGenFun_mono_deg {Δ : ℕ} (hΔ : 2 ≤ Δ) (g : ℕ) {i j : ℕ} (hij : i ≤ j)
    {b : ℝ} (hb : 0 ≤ b) :
    maxLargeRootedTreeGenFun Δ g i b ≤ maxLargeRootedTreeGenFun Δ g j b := by
  refine csSup_le_csSup (bddAbove_largeTreeSet hΔ g j hb) (largeTreeSet_nonempty Δ g i b) ?_
  rintro r ⟨n, G, v, hmax, heg, hv1, hv2, rfl⟩
  exact ⟨n, G, v, hmax, heg, hv1, hv2.trans hij, rfl⟩

/-- `maxLargeRootedTreeGenFun` depends on `b` only through `treeGenArg Δ b`. -/
theorem maxLargeRootedTreeGenFun_congr_treeGenArg {Δ g i : ℕ} {b₁ b₂ : ℝ}
    (h : treeGenArg Δ b₁ = treeGenArg Δ b₂) :
    maxLargeRootedTreeGenFun Δ g i b₁ = maxLargeRootedTreeGenFun Δ g i b₂ := by
  rw [maxLargeRootedTreeGenFun_def, maxLargeRootedTreeGenFun_def, h]

/-- Global maximum of `treeGenArg Δ` on `[0, ∞)` for `3 ≤ Δ`: `treeGenArg Δ b` is at most
`treeGenArg Δ ((Δ - 1) / (Δ - 2))`. -/
theorem treeGenArg_le_at_div {Δ : ℕ} (hΔ : 3 ≤ Δ) {b : ℝ} (hb : 0 ≤ b) :
    treeGenArg Δ b ≤ treeGenArg Δ ((Δ - 1 : ℝ) / (Δ - 2 : ℝ)) := by
  let m : ℕ := Δ - 1
  have hm2 : 2 ≤ m := by omega
  have hm_cast : (m : ℝ) = (Δ - 1 : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (Δ - 2 : ℝ) := by
    have hsub : m - 1 = Δ - 2 := by omega
    rw [hsub, Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (Δ - 2 : ℝ) := by rw [← hm1_cast]; exact_mod_cast (by omega : 0 < m - 1)
  let b_star : ℝ := (Δ - 1 : ℝ) / (Δ - 2 : ℝ)
  have hb_star_pos : 0 < b_star := div_pos (hm_cast ▸ hm_pos) hm1_pos
  rw [treeGenArg_eq_div_pow (by omega) hb, treeGenArg_eq_div_pow (by omega) hb_star_pos.le,
    show Δ - 1 = m from rfl, ← hm_cast]
  have hf_star : 1 + b_star / (m : ℝ) = (m : ℝ) / (Δ - 2 : ℝ) := by
    dsimp [b_star]; rw [← hm_cast]; field_simp; linarith
  have h_ratio : (1 + b / (m : ℝ)) / (1 + b_star / (m : ℝ)) =
      1 + (b / b_star - 1) / (m : ℝ) := by
    rw [hf_star]; dsimp [b_star]; rw [← hm_cast]
    field_simp
    rw [hm_cast]; ring
  have ha_ge : -2 ≤ (b / b_star - 1) / (m : ℝ) := by
    have h0 : 0 ≤ b / b_star := div_nonneg hb hb_star_pos.le
    have h2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have : -1 / (m : ℝ) ≤ (b / b_star - 1) / (m : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hm_pos.le
    have : (-2 : ℝ) ≤ -1 / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]; linarith
    linarith
  have hbern := one_add_mul_le_pow ha_ge m
  have hsimp : 1 + (m : ℝ) * ((b / b_star - 1) / (m : ℝ)) = b / b_star := by field_simp; ring
  rw [hsimp, ← h_ratio, div_pow] at hbern
  have hf_star_pos : 0 < (1 + b_star / (m : ℝ)) ^ m := pow_pos (by positivity) m
  have hf_b_pos : 0 < (1 + b / (m : ℝ)) ^ m := pow_pos (by positivity) m
  rw [le_div_iff₀ hf_star_pos, div_mul_eq_mul_div, div_le_iff₀ hb_star_pos] at hbern
  rw [div_le_div_iff₀ (mul_pos hm_pos hf_b_pos) (mul_pos hm_pos hf_star_pos)]
  nlinarith

/-- For `3 ≤ Δ` and any `b > 0`, there exists `b' ∈ (0, (Δ - 1) / (Δ - 2)]` with
`treeGenArg Δ b' = treeGenArg Δ b`. -/
theorem exists_Ioc_treeGenArg_eq {Δ : ℕ} (hΔ : 3 ≤ Δ) {b : ℝ} (hb : 0 < b) :
    ∃ b' ∈ Set.Ioc 0 ((Δ - 1 : ℝ) / (Δ - 2 : ℝ)), treeGenArg Δ b' = treeGenArg Δ b := by
  let b_star : ℝ := (Δ - 1 : ℝ) / (Δ - 2 : ℝ)
  by_cases hle : b ≤ b_star
  · exact ⟨b, ⟨hb, hle⟩, rfl⟩
  · push Not at hle
    have hd_pos : (0 : ℝ) < (Δ - 1 : ℝ) := by
      have : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      linarith
    have hd2_pos : (0 : ℝ) < (Δ - 2 : ℝ) := by
      have : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      linarith
    have hb_star_pos : 0 < b_star := div_pos hd_pos hd2_pos
    let φ : ℝ → ℝ := fun t ↦ t / ((Δ - 1 : ℝ) * (1 + t / (Δ - 1 : ℝ)) ^ (Δ - 1))
    have hφ_eq : ∀ {t : ℝ}, 0 ≤ t → φ t = treeGenArg Δ t := fun ht ↦
      (treeGenArg_eq_div_pow (by omega) ht).symm
    have hcont : ContinuousOn φ (Set.Icc 0 b_star) := by
      refine ContinuousOn.div continuousOn_id ?_ fun t ht ↦ ?_
      · exact continuousOn_const.mul
          ((continuousOn_const.add (continuousOn_id.div_const _)).pow _)
      · have ht0 : 0 ≤ t := ht.1
        positivity
    have h0 : φ 0 = 0 := by simp [φ]
    have hpos : 0 < φ b := by dsimp [φ]; positivity
    have hmax : φ b ≤ φ b_star := by
      rw [hφ_eq hb.le, hφ_eq hb_star_pos.le]; exact treeGenArg_le_at_div hΔ hb.le
    obtain ⟨b', hb'Icc, hb'eq⟩ := intermediate_value_Icc hb_star_pos.le hcont
      ⟨by rw [h0]; exact hpos.le, hmax⟩
    have hb'pos : 0 < b' := lt_of_le_of_ne hb'Icc.1 fun h0' ↦ by
      rw [← h0', h0] at hb'eq; linarith
    refine ⟨b', ⟨hb'pos, hb'Icc.2⟩, ?_⟩
    rw [← hφ_eq hb'pos.le, ← hφ_eq hb.le, hb'eq]

end MaxLargeTreeGenFun

/-! ### 2. Exact Cycle Formula and Zero-Free Disk for $\Delta \le 2$ -/

section MaxDegreeTwo

private lemma degree_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] (x : S) :
    (G.induce S).degree x ≤ G.degree x.1 := by
  let emb : (G.induce S).neighborSet x ↪ G.neighborSet x.1 :=
    ⟨fun w ↦ ⟨w.1.1, w.2⟩, fun a b h ↦
      Subtype.ext (Subtype.ext (congrArg (fun y : G.neighborSet x.1 ↦ (y : V)) h))⟩
  have h := Fintype.card_le_of_injective emb emb.injective
  rwa [card_neighborSet_eq_degree, card_neighborSet_eq_degree] at h

private lemma maxDegree_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] :
    (G.induce S).maxDegree ≤ G.maxDegree :=
  maxDegree_le_of_forall_degree_le _ _ fun x ↦
    (degree_induce_le G S x).trans (G.degree_le_maxDegree x.1)

private lemma maxDegree_le_of_le {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (hle : G₁ ≤ G₂) :
    G₁.maxDegree ≤ G₂.maxDegree :=
  maxDegree_le_of_forall_degree_le _ _ fun v ↦
    (Finset.card_le_card fun w hw ↦
      (G₂.mem_neighborFinset v w).mpr (hle ((G₁.mem_neighborFinset v w).mp hw))).trans
      (G₂.degree_le_maxDegree v)

private lemma forestPolynomial_eq_mul_induce_of_leaf {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} (hadj : G.Adj u v) (huniq : ∀ w, G.Adj u w → w = v) :
    G.forestPolynomial =
      (1 + Polynomial.X) * (G.induce ({u}ᶜ : Set V)).forestPolynomial := by
  obtain ⟨ord, hmin, hmax⟩ := exists_linearOrder_min_max_incident u v
  let G' := G.deleteEdges {s(u, v)}
  have hiso_u : ∀ w, ¬ G'.Adj u w := fun w hw ↦
    (deleteEdges_adj.mp hw).2 (Set.mem_singleton_iff.mpr (huniq w (deleteEdges_adj.mp hw).1 ▸ rfl))
  have hdel : G'.forestPolynomial = (G.induce ({u}ᶜ : Set V)).forestPolynomial := by
    have h1 := forestPolynomial_induce_ne_of_forall_not_adj hiso_u
    have hset : ({x : V | x ≠ u} : Set V) = ({u}ᶜ : Set V) := rfl
    rw [hset, induce_deleteEdges_singleton_compl_of_mem (Set.mem_singleton u)] at h1
    exact h1.symm
  have huniq_T : ∀ T : Set (Sym2 V),
      (IsBCFRootedTreeAt G' ord u T ∧ Disjoint (rootedTreeVerts u T) (G'.neighborSet v)) ↔
        T = ∅ := by
    intro T; refine ⟨fun h ↦ (isRootedTreeAt_iff_eq_empty_of_forall_not_adj hiso_u).mp
      h.1.isRootedTreeAt, ?_⟩
    rintro rfl; refine ⟨isBCFRootedTreeAt_empty G' ord u, ?_⟩
    rw [rootedTreeVerts_empty, Set.disjoint_singleton_left, mem_neighborSet]
    exact fun hvu ↦ hiso_u v hvu.symm
  let _ : Unique {T : Set (Sym2 V) // IsBCFRootedTreeAt G' ord u T ∧
      Disjoint (rootedTreeVerts u T) (G'.neighborSet v)} :=
    { default := ⟨∅, (huniq_T ∅).mpr rfl⟩
      uniq := fun T ↦ Subtype.ext ((huniq_T T.1).mp T.2) }
  have hcon : (G.contractEdge s(u, v)).forestPolynomial =
      (G.induce ({u}ᶜ : Set V)).forestPolynomial := by
    rw [forestPolynomial_contractEdge_eq_finsum_bcfRootedTree G ord hadj (fun f _ ↦ hmin f)
      (fun f g _ hne hvf _ hvg ↦ hmax hne hvf hvg), finsum_unique]
    change Polynomial.X ^ (∅ : Set (Sym2 V)).ncard *
      (G.induce (rootedTreeVerts u (∅ : Set (Sym2 V)))ᶜ).forestPolynomial = _
    rw [Set.ncard_empty, pow_zero, one_mul, rootedTreeVerts_empty]
  rw [hadj.forestPolynomial_eq_deleteEdges_add_X_mul_contractEdge, hdel, hcon]; ring

private lemma two_distinct_incidents_of_internal {V : Type*} {H : SimpleGraph V} {x y : V}
    (p : H.Walk x y) (hnd : p.edges.Nodup) {z : V} (hz : z ∈ p.support) (hzx : z ≠ x)
    (hzy : z ≠ y) : ∃ a b : V, a ≠ b ∧ a ∈ p.support ∧ b ∈ p.support ∧ H.Adj z a ∧ H.Adj z b := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    exact False.elim (hzx hz)
  | @cons u w _ hadj q ih =>
    rw [Walk.edges_cons, List.nodup_cons] at hnd
    by_cases hzw : z = w
    · subst hzw
      cases q with
      | nil => exact False.elim (hzy rfl)
      | @cons _ c _ hadj_wc r =>
        have huc : u ≠ c := fun h ↦ by
          subst h; exact hnd.1 (by simp [Sym2.eq_swap])
        exact ⟨u, c, huc, List.mem_cons_self,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ r.start_mem_support), hadj.symm, hadj_wc⟩
    · have hzq : z ∈ q.support := (List.mem_cons.mp hz).resolve_left hzx
      obtain ⟨a, b, hab, ha, hb, hza, hzb⟩ := ih hnd.2 hzq hzw hzy
      exact ⟨a, b, hab, List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, hza, hzb⟩

/-- Exact reversed forest polynomial of any finite connected `2`-regular graph `G`:
$F_G(X) = (1 + X)((1 + X)^{|V| - 1} - X^{|V| - 1})$. -/
theorem forestPolynomial_eq_of_connected_regular_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : ∀ w : V, G.degree w = 2) :
    G.forestPolynomial =
      (1 + Polynomial.X) *
        ((1 + Polynomial.X) ^ (Fintype.card V - 1) - Polynomial.X ^ (Fintype.card V - 1)) := by
  classical
  obtain ⟨u⟩ := hconn.nonempty
  have hcard_nb_u : (G.neighborFinset u).card = 2 := by rw [G.card_neighborFinset_eq_degree, hreg u]
  obtain ⟨v, v₂, hvv₂, hnb_u⟩ := Finset.card_eq_two.mp hcard_nb_u
  have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp (by rw [hnb_u]; simp)
  have hadj_v₂ : G.Adj u v₂ := (G.mem_neighborFinset u v₂).mp (by rw [hnb_u]; simp)
  have hm3 : 3 ≤ Fintype.card V := by
    have hcard3 : ({u, v, v₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · exact Finset.notMem_singleton.mpr hvv₂
      · simp [hadj.ne, hadj_v₂.ne]
    exact hcard3 ▸ Finset.card_le_univ ({u, v, v₂} : Finset V)
  let H := G.deleteEdges {s(u, v)}
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  have hdegH_u : H.degree u = 1 := by
    have hnb : H.neighborFinset u = {v₂} := by
      ext x; simp only [mem_neighborFinset, H, deleteEdges_adj, Set.mem_singleton_iff,
        Finset.mem_singleton]
      refine ⟨fun ⟨hx, hne⟩ ↦ ?_, fun hx ↦ ?_⟩
      · have hmem : x ∈ ({v, v₂} : Finset V) := hnb_u ▸ (G.mem_neighborFinset u x).mpr hx
        rcases Finset.mem_insert.mp hmem with rfl | hxv₂
        · exact False.elim (hne rfl)
        · exact Finset.mem_singleton.mp hxv₂
      · subst hx; exact ⟨hadj_v₂, fun heq ↦
          (Sym2.eq_iff.mp heq).elim (fun h ↦ hvv₂ h.2.symm) (fun h ↦ hadj_v₂.ne h.2.symm)⟩
    rw [← H.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
  have hcard_nb_v : (G.neighborFinset v).card = 2 := by rw [G.card_neighborFinset_eq_degree, hreg v]
  have hu_mem_v : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj.symm
  have hcard_erase_v : ((G.neighborFinset v).erase u).card = 1 := by
    rw [Finset.card_erase_of_mem hu_mem_v, hcard_nb_v]
  obtain ⟨w, hw_singleton⟩ := Finset.card_eq_one.mp hcard_erase_v
  have hnbH_v : H.neighborFinset v = {w} := by
    rw [← hw_singleton]; ext x
    simp only [mem_neighborFinset, H, deleteEdges_adj, Set.mem_singleton_iff, Finset.mem_erase]
    refine ⟨fun ⟨hx, hne⟩ ↦ ⟨fun hxu ↦ hne (hxu ▸ Sym2.eq_swap), hx⟩,
      fun ⟨hne, hx⟩ ↦ ⟨hx, fun heq ↦
        (Sym2.eq_iff.mp heq).elim (fun h ↦ hx.ne h.2.symm) (fun h ↦ hne h.2)⟩⟩
  have hdegH_v : H.degree v = 1 := by
    rw [← H.card_neighborFinset_eq_degree, hnbH_v, Finset.card_singleton]
  have hadjH_vw : H.Adj v w := (H.mem_neighborFinset v w).mp (by rw [hnbH_v]; simp)
  have hdegH_other : ∀ z : V, z ≠ u → z ≠ v → H.degree z = 2 := fun z hzu hzv ↦ by
    have hnb : H.neighborFinset z = G.neighborFinset z := by
      ext x; simp only [mem_neighborFinset, H, deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun heq ↦
        (Sym2.eq_iff.mp heq).elim (fun hh ↦ hzu hh.1) (fun hh ↦ hzv hh.1)⟩⟩
    rw [← H.card_neighborFinset_eq_degree, hnb, G.card_neighborFinset_eq_degree, hreg z]
  have hreachH_uv : H.Reachable u v := by
    by_contra hnreach
    let S : Set V := {x | H.Reachable u x}
    let _ : Fintype S := Fintype.ofFinite S
    let HS := H.induce S
    let _ : DecidableRel HS.Adj := Classical.decRel HS.Adj
    have huS : u ∈ S := Reachable.refl u
    have hvS : v ∉ S := hnreach
    have hdeg_HS : ∀ x : S, HS.degree x = H.degree x.1 := fun x ↦ by
      rw [← HS.ncard_neighborSet, ← H.ncard_neighborSet]
      have himg : Subtype.val '' HS.neighborSet x = H.neighborSet x.1 := by
        ext y; simp only [Set.mem_image, mem_neighborSet, Subtype.exists]
        exact ⟨fun ⟨z, _, hz, hzy⟩ ↦ hzy ▸ hz, fun hy ↦
          ⟨y, x.2.trans hy.reachable, hy, rfl⟩⟩
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    have hodd_set : (Finset.univ.filter fun x : S ↦ Odd (HS.degree x)) = {⟨u, huS⟩} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        hdeg_HS x]
      by_cases hxu : x.1 = u
      · refine ⟨fun _ ↦ Subtype.ext hxu, fun _ ↦ ?_⟩
        rw [hxu, hdegH_u]; exact odd_one
      · have hxv : x.1 ≠ v := fun h ↦ hvS (h ▸ x.2)
        rw [hdegH_other x.1 hxu hxv]
        exact ⟨fun h ↦ False.elim (by rw [Nat.odd_iff] at h; omega),
          fun h ↦ False.elim (hxu (congrArg Subtype.val h))⟩
    have heven := HS.even_card_odd_degree_vertices
    rw [hodd_set, Finset.card_singleton] at heven
    rcases heven with ⟨k, hk⟩; omega
  have hconnH : H.Connected := by
    rw [connected_iff_exists_forall_reachable]; refine ⟨u, fun z ↦ ?_⟩
    obtain ⟨p⟩ := hconn u z
    have hwalk : ∀ {a b : V}, G.Walk a b → H.Reachable a b := by
      intro a b q; induction q with
      | nil => exact Reachable.refl _
      | @cons x y _ hxy _ ih =>
        refine Reachable.trans ?_ ih
        by_cases heq : s(x, y) = s(u, v)
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hreachH_uv
          · exact hreachH_uv.symm
        · exact (deleteEdges_adj.mpr ⟨hxy, Set.notMem_singleton_iff.mpr heq⟩).reachable
    exact hwalk p
  have hcardG_edges : G.edgeFinset.card = Fintype.card V := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    simp only [hreg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum; omega
  have hcardH_edges : H.edgeFinset.card = Fintype.card V - 1 := by
    have hsub : H.edgeFinset = G.edgeFinset.erase s(u, v) := by
      ext e; simp [H, mem_edgeFinset, edgeSet_deleteEdges, and_comm]
    rw [hsub, Finset.card_erase_of_mem (G.mem_edgeFinset.mpr hadj), hcardG_edges]
  have hTreeH : H.IsTree := by
    rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_of_subtype H.edgeFinset (fun _ ↦ H.mem_edgeFinset), hcardH_edges]
    exact ⟨hconnH, by omega⟩
  obtain ⟨p, hp, hp_uniq⟩ := hTreeH.existsUnique_path u v
  have hp_supp_all : ∀ z : V, z ∈ p.support := by
    let Sp : Set V := {z | z ∈ p.support}
    have hclosed : ∀ a ∈ Sp, ∀ b : V, H.Adj a b → b ∈ Sp := by
      intro a ha b hab
      by_cases hau : a = u
      · subst hau
        cases p with
        | nil => exact False.elim (hadj.ne rfl)
        | @cons _ x _ hadj_ux q =>
          have hsub : ({b, x} : Finset V) ⊆ H.neighborFinset a := by
            intro y hy; rw [H.mem_neighborFinset]
            rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact hab
            · exact Finset.mem_singleton.mp hy' ▸ hadj_ux
          have hle := (Finset.card_le_card hsub).trans_eq
            (H.card_neighborFinset_eq_degree a ▸ hdegH_u)
          have hbx : b = x := by
            by_contra hne; rw [Finset.card_pair hne] at hle; omega
          subst hbx; exact List.mem_cons_of_mem _ q.start_mem_support
      · by_cases hav : a = v
        · subst hav
          cases hpr : p.reverse with
          | nil =>
            have hp_nil : p.Nil := by
              rw [← Walk.length_eq_zero_iff, ← Walk.length_reverse, hpr]; rfl
            exact False.elim (Walk.not_nil_of_ne hadj.ne hp_nil)
          | @cons _ c _ hadj_vx q =>
            have hbx : b = c := by
              have h1 : b ∈ H.neighborFinset a := (H.mem_neighborFinset a b).mpr hab
              have h2 : c ∈ H.neighborFinset a := (H.mem_neighborFinset a c).mpr hadj_vx
              rw [hnbH_v, Finset.mem_singleton] at h1 h2; exact h1.trans h2.symm
            subst hbx
            have hx_rev : b ∈ p.reverse.support := by
              rw [hpr]; exact List.mem_cons_of_mem _ q.start_mem_support
            rwa [Walk.support_reverse, List.mem_reverse] at hx_rev
        · obtain ⟨c₁, c₂, hc12, hc1s, hc2s, hac1, hac2⟩ :=
            two_distinct_incidents_of_internal p hp.edges_nodup ha hau hav
          have hsub : ({c₁, c₂} : Finset V) ⊆ H.neighborFinset a := by
            intro y hy; rw [H.mem_neighborFinset]
            rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact hac1
            · exact Finset.mem_singleton.mp hy' ▸ hac2
          have hcard_eq : ({c₁, c₂} : Finset V).card = (H.neighborFinset a).card := by
            rw [Finset.card_pair hc12, H.card_neighborFinset_eq_degree, hdegH_other a hau hav]
          have heq_nb := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
          have hb_mem : b ∈ ({c₁, c₂} : Finset V) := heq_nb ▸ (H.mem_neighborFinset a b).mpr hab
          rcases Finset.mem_insert.mp hb_mem with rfl | hb'
          · exact hc1s
          · exact Finset.mem_singleton.mp hb' ▸ hc2s
    intro z
    obtain ⟨q⟩ := hconnH u z
    have hwalk_Sp : ∀ {x y : V}, H.Walk x y → x ∈ Sp → y ∈ Sp := by
      intro x y r hx; induction r with
      | nil => exact hx
      | @cons a b _ hab _ ih => exact ih (hclosed a hx b hab)
    exact hwalk_Sp q p.start_mem_support
  have hp_edges : {e : Sym2 V | e ∈ p.edges} = H.edgeSet := by
    have hlen_supp : p.support.length = Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hp.support_nodup]
      have huniv : p.support.toFinset = Finset.univ := by
        ext z; simp [hp_supp_all z]
      rw [huniv, Finset.card_univ]
    have hlen_p : p.length = H.edgeFinset.card := by
      have hs := p.length_support; omega
    have hsub_fin : p.edges.toFinset ⊆ H.edgeFinset := fun e he ↦
      H.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
    have hcard_fin : H.edgeFinset.card ≤ p.edges.toFinset.card := by
      rw [List.toFinset_card_of_nodup hp.edges_nodup, p.length_edges, hlen_p]
    have heq_fin := Finset.eq_of_subset_of_card_le hsub_fin hcard_fin
    ext e; rw [← H.mem_edgeFinset, ← heq_fin, List.mem_toFinset]; rfl
  obtain ⟨ord, hmin, hmax⟩ := exists_linearOrder_min_max_incident u v
  let T₁ : Set (Sym2 V) := H.edgeSet \ {s(v, w)}
  let T₂ : Set (Sym2 V) := H.edgeSet
  have hH_bcf_all : ∀ T : Set (Sym2 V), T ⊆ H.edgeSet → H.IsBrokenCircuitFree ord T := by
    intro T hT
    rw [isBrokenCircuitFree_iff_forall_not_isBrokenCircuit]
    refine ⟨hT, fun B ⟨γ, _, _, _, _⟩ _ ↦ ?_⟩
    obtain ⟨x, c, hc, _⟩ := γ.exists_ofWalk_eq
    exact hTreeH.isAcyclic c hc
  have hnbH_v_set : H.neighborSet v = {w} := by
    ext x; simp only [mem_neighborSet, ← H.mem_neighborFinset, hnbH_v, Finset.mem_singleton]
    rfl
  have hw_ne_u : w ≠ u := fun hwu ↦ by
    subst hwu; exact (deleteEdges_adj.mp hadjH_vw).2 Sym2.eq_swap
  obtain ⟨qw, hqw, _⟩ := hTreeH.existsUnique_path u w
  have hv_not_qw : v ∉ qw.support := fun hvs ↦ by
    obtain ⟨c₁, c₂, hc12, _, _, hvc1, hvc2⟩ :=
      two_distinct_incidents_of_internal qw hqw.edges_nodup hvs hadj.symm.ne hadjH_vw.ne
    have h1 : c₁ = w := Set.mem_singleton_iff.mp (hnbH_v_set ▸ hvc1)
    have h2 : c₂ = w := Set.mem_singleton_iff.mp (hnbH_v_set ▸ hvc2)
    exact hc12 (h1.trans h2.symm)
  have hqw_concat_eq : qw.concat hadjH_vw.symm = p :=
    hp_uniq (qw.concat hadjH_vw.symm) (Walk.IsPath.concat hqw hv_not_qw hadjH_vw.symm)
  have hqw_edges : {e : Sym2 V | e ∈ qw.edges} = T₁ := by
    ext e; refine ⟨fun he ↦ ⟨qw.edges_subset_edgeSet he, fun heq ↦ ?_⟩, fun ⟨heH, hne⟩ ↦ ?_⟩
    · rw [Set.mem_singleton_iff] at heq
      have hvm : v ∈ e := heq ▸ Sym2.mem_mk_left v w
      induction e using Sym2.ind with | _ a b =>
      rcases Sym2.mem_iff.mp hvm with rfl | rfl
      · exact hv_not_qw (qw.fst_mem_support_of_mem_edges he)
      · exact hv_not_qw (qw.snd_mem_support_of_mem_edges he)
    · have hep : e ∈ (qw.concat hadjH_vw.symm).edges := by
        rw [hqw_concat_eq]
        change e ∈ {e' : Sym2 V | e' ∈ p.edges}
        rw [hp_edges]; exact heH
      rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hep
      exact hep.resolve_right fun heq ↦ hne (Set.mem_singleton_iff.mpr (heq.trans Sym2.eq_swap))
  have hT_iff : ∀ T : Set (Sym2 V),
      (IsBCFRootedTreeAt H ord u T ∧ (rootedTreeVerts u T ∩ H.neighborSet v).Nonempty) ↔
        T = T₁ ∨ T = T₂ := by
    intro T; rw [hnbH_v_set, Set.inter_singleton_nonempty, mem_rootedTreeVerts_iff]
    refine ⟨fun ⟨hT, hrw⟩ ↦ ?_, fun h_or ↦ ?_⟩
    · obtain ⟨q₀, hq₀⟩ := hrw.exists_isPath
      let qH : H.Walk u w := q₀.mapLe hT.isRootedTreeAt.fromEdgeSet_le
      have hqH_eq : qH = qw := congrArg Subtype.val
        (hTreeH.isAcyclic.subsingleton_path u w |>.elim ⟨qH, hq₀.mapLe _⟩ ⟨qw, hqw⟩)
      have hT₁_sub : T₁ ⊆ T := by
        rw [← hqw_edges]; intro e he
        have he0 : e ∈ q₀.edges := by
          rw [← Walk.edges_mapLe_eq_edges hT.isRootedTreeAt.fromEdgeSet_le q₀]
          change e ∈ qH.edges; rw [hqH_eq]; exact he
        have hed := q₀.edges_subset_edgeSet he0
        rw [SimpleGraph.edgeSet_fromEdgeSet] at hed; exact hed.1
      have hT_sub : T ⊆ T₂ := hT.subset_edgeSet
      by_cases hvwT : s(v, w) ∈ T
      · refine Or.inr (Set.Subset.antisymm hT_sub fun e he ↦ ?_)
        by_cases hevw : e = s(v, w)
        · exact hevw ▸ hvwT
        · exact hT₁_sub ⟨he, hevw⟩
      · exact Or.inl (Set.Subset.antisymm (fun e he ↦ ⟨hT_sub he, fun h ↦ hvwT (h ▸ he)⟩) hT₁_sub)
    · have hqw_trans : ∀ {T : Set (Sym2 V)}, T₁ ⊆ T →
          (SimpleGraph.fromEdgeSet T).Reachable u w := fun hsub ↦
        ⟨qw.transfer _ fun e he ↦ by
          rw [SimpleGraph.edgeSet_fromEdgeSet]
          exact ⟨hsub (hqw_edges ▸ he), H.not_isDiag_of_mem_edgeSet (qw.edges_subset_edgeSet he)⟩⟩
      rcases h_or with rfl | rfl
      · refine ⟨isBCFRootedTreeAt_iff.mpr ⟨hH_bcf_all T₁ Set.sdiff_subset, ?_⟩,
          hqw_trans Set.Subset.rfl⟩
        rw [isRootedTreeAt_iff]
        refine ⟨Set.sdiff_subset, hTreeH.isAcyclic.anti
          (H.fromEdgeSet_le.mpr (Set.sdiff_subset.trans Set.sdiff_subset)), fun e he ↦ ?_⟩
        have heq : e ∈ qw.edges := by rw [← hqw_edges] at he; exact he
        induction e using Sym2.ind with | _ a b =>
        let qT := qw.transfer (SimpleGraph.fromEdgeSet T₁) fun f hf ↦ by
          rw [SimpleGraph.edgeSet_fromEdgeSet]
          exact ⟨hqw_edges ▸ hf, H.not_isDiag_of_mem_edgeSet (qw.edges_subset_edgeSet hf)⟩
        have ha_supp : a ∈ qT.support := by
          rw [Walk.support_transfer]; exact qw.fst_mem_support_of_mem_edges heq
        have hwalk_r : ∀ {x y : V} (r : (SimpleGraph.fromEdgeSet T₁).Walk x y),
            a ∈ r.support → (SimpleGraph.fromEdgeSet T₁).Reachable x a := by
          intro x y r ha'; induction r with
          | nil =>
            simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at ha'
            subst ha'; rfl
          | cons hadj_r s ih =>
            exact (List.mem_cons.mp ha').elim (fun h ↦ h ▸ Reachable.refl _)
              fun h ↦ hadj_r.reachable.trans (ih h)
        exact ⟨a, Sym2.mem_mk_left a b, hwalk_r qT ha_supp⟩
      · refine ⟨isBCFRootedTreeAt_iff.mpr ⟨hH_bcf_all T₂ Set.Subset.rfl, ?_⟩,
          hqw_trans Set.sdiff_subset⟩
        have hfrom : SimpleGraph.fromEdgeSet T₂ = H := SimpleGraph.fromEdgeSet_edgeSet H
        rw [isRootedTreeAt_iff, hfrom]
        refine ⟨Set.Subset.rfl, hTreeH.isAcyclic, fun e he ↦ ?_⟩
        induction e using Sym2.ind with | _ a _ =>
        exact ⟨a, Sym2.mem_mk_left a _, hconnH u a⟩
  have hT12_ne : T₁ ≠ T₂ := fun heq ↦ by
    have hmem : s(v, w) ∈ T₂ := H.mem_edgeSet.mpr hadjH_vw
    exact (heq ▸ hmem).2 rfl
  have hverts_T₁ : (rootedTreeVerts u T₁)ᶜ = ({v} : Set V) := by
    ext z; simp only [Set.mem_compl_iff, mem_rootedTreeVerts_iff, Set.mem_singleton_iff]
    refine ⟨fun hnr ↦ ?_, fun hzv hr ↦ ?_⟩
    · by_contra hzv
      have hz_supp : z ∈ qw.support := by
        have hzp : z ∈ (qw.concat hadjH_vw.symm).support := by
          rw [hqw_concat_eq]; exact hp_supp_all z
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hzp
        exact hzp.resolve_right hzv
      let qT := qw.transfer (SimpleGraph.fromEdgeSet T₁) fun f hf ↦ by
        rw [SimpleGraph.edgeSet_fromEdgeSet]
        exact ⟨hqw_edges ▸ hf, H.not_isDiag_of_mem_edgeSet (qw.edges_subset_edgeSet hf)⟩
      have hz_qT : z ∈ qT.support := by rwa [Walk.support_transfer]
      have hwalk_r : ∀ {x y : V} (r : (SimpleGraph.fromEdgeSet T₁).Walk x y),
          z ∈ r.support → (SimpleGraph.fromEdgeSet T₁).Reachable x z := by
        intro x y r hz'; induction r with
        | nil =>
          simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz'
          subst hz'; rfl
        | cons hadj_r s ih =>
          exact (List.mem_cons.mp hz').elim (fun h ↦ h ▸ Reachable.refl _)
            fun h ↦ hadj_r.reachable.trans (ih h)
      exact hnr (hwalk_r qT hz_qT)
    · subst hzv
      obtain ⟨r⟩ := hr
      have hv_walk : ∀ {a b : V}, (SimpleGraph.fromEdgeSet T₁).Walk a b → b = z → a = z := by
        intro a b s hbz; induction s with
        | nil => exact hbz
        | @cons x y _ hxy _ ih =>
          have hy : y = z := ih hbz; subst hy
          have hxyH : H.Adj x y := H.mem_edgeSet.mp hxy.1.1
          have hxw : x = w := Set.mem_singleton_iff.mp (hnbH_v_set ▸ hxyH.symm)
          subst hxw
          exact False.elim (hxy.1.2 (Set.mem_singleton_iff.mpr Sym2.eq_swap))
      exact hadj.ne (hv_walk r rfl)
  have hverts_T₂ : (rootedTreeVerts u T₂)ᶜ = ∅ := by
    ext z; simp only [Set.mem_compl_iff, mem_rootedTreeVerts_iff, Set.mem_empty_iff_false,
      iff_false, not_not]
    rw [SimpleGraph.fromEdgeSet_edgeSet H]; exact hconnH u z
  have hncard_T₂ : T₂.ncard = Fintype.card V - 1 := by
    rw [show T₂ = (H.edgeFinset : Set (Sym2 V)) by simp [T₂], Set.ncard_coe_finset, hcardH_edges]
  have hncard_T₁ : T₁.ncard = Fintype.card V - 2 := by
    have hmem : s(v, w) ∈ H.edgeSet := H.mem_edgeSet.mpr hadjH_vw
    have hins := Set.ncard_sdiff_singleton_of_mem hmem
    change T₁.ncard = T₂.ncard - 1 at hins
    rw [hins, hncard_T₂]; omega
  let InterTree := {T : Set (Sym2 V) // IsBCFRootedTreeAt H ord u T ∧
    (rootedTreeVerts u T ∩ H.neighborSet v).Nonempty}
  let _ : Fintype InterTree := Fintype.ofFinite _
  have hdiff : H.forestPolynomial - (G.contractEdge s(u, v)).forestPolynomial =
      Polynomial.X ^ (Fintype.card V - 2) + Polynomial.X ^ (Fintype.card V - 1) := by
    rw [forestPolynomial_deleteEdges_sub_contractEdge_eq_finsum_bcfRootedTree G ord hadj
      (fun f _ ↦ hmin f) (fun f g _ hne hvf _ hvg ↦ hmax hne hvf hvg), finsum_eq_sum_of_fintype]
    let t₁ : InterTree := ⟨T₁, (hT_iff T₁).mpr (Or.inl rfl)⟩
    let t₂ : InterTree := ⟨T₂, (hT_iff T₂).mpr (Or.inr rfl)⟩
    have huniv : (Finset.univ : Finset InterTree) = {t₁, t₂} := by
      ext t; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases (hT_iff t.1).mp t.2 with h1 | h2
      · exact Or.inl (Subtype.ext h1)
      · exact Or.inr (Subtype.ext h2)
    have ht12_ne : t₁ ≠ t₂ := fun h ↦ hT12_ne (congrArg Subtype.val h)
    change ∑ t : InterTree, Polynomial.X ^ t.1.ncard *
      (G.induce (rootedTreeVerts u t.1)ᶜ).forestPolynomial = _
    rw [huniv, Finset.sum_pair ht12_ne]
    have hF1 : (G.induce (rootedTreeVerts u T₁)ᶜ).forestPolynomial = 1 := by
      rw [hverts_T₁, show G.induce ({v} : Set V) = ⊥ from Subsingleton.elim _ _,
        forestPolynomial_bot]
    have hF2 : (G.induce (rootedTreeVerts u T₂)ᶜ).forestPolynomial = 1 := by
      rw [hverts_T₂]; exact forestPolynomial_of_isEmpty _
    dsimp only [t₁, t₂]
    rw [hncard_T₁, hncard_T₂, hF1, hF2, mul_one, mul_one]
  have hFH : H.forestPolynomial = (1 + Polynomial.X) ^ (Fintype.card V - 1) := by
    rw [hTreeH.forestPolynomial_eq, Nat.card_eq_fintype_card]
  have hcon : (G.contractEdge s(u, v)).forestPolynomial =
      (1 + Polynomial.X) ^ (Fintype.card V - 1) -
        (Polynomial.X ^ (Fintype.card V - 2) + Polynomial.X ^ (Fintype.card V - 1)) := by
    rw [← hFH, ← hdiff]; ring
  have hpow_pred : (Polynomial.X : Polynomial ℤ) * Polynomial.X ^ (Fintype.card V - 2) =
      Polynomial.X ^ (Fintype.card V - 1) := by
    rw [← pow_succ', show Fintype.card V - 2 + 1 = Fintype.card V - 1 by omega]
  rw [hadj.forestPolynomial_eq_deleteEdges_add_X_mul_contractEdge]
  change H.forestPolynomial + Polynomial.X * (G.contractEdge s(u, v)).forestPolynomial =
    (1 + Polynomial.X) *
      ((1 + Polynomial.X) ^ (Fintype.card V - 1) - Polynomial.X ^ (Fintype.card V - 1))
  rw [hFH, hcon]
  calc (1 + Polynomial.X) ^ (Fintype.card V - 1) +
        Polynomial.X * ((1 + Polynomial.X) ^ (Fintype.card V - 1) -
          (Polynomial.X ^ (Fintype.card V - 2) + Polynomial.X ^ (Fintype.card V - 1)))
      = (1 + Polynomial.X) * (1 + Polynomial.X) ^ (Fintype.card V - 1) -
          (Polynomial.X * Polynomial.X ^ (Fintype.card V - 2) +
            Polynomial.X * Polynomial.X ^ (Fintype.card V - 1)) := by ring
    _ = (1 + Polynomial.X) *
          ((1 + Polynomial.X) ^ (Fintype.card V - 1) - Polynomial.X ^ (Fintype.card V - 1)) := by
        rw [hpow_pred]; ring

private lemma forestPolynomial_ne_zero_maxDegree_two_aux {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    ∀ (m : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V ≤ m → G.maxDegree ≤ 2 → Polynomial.aeval z G.forestPolynomial ≠ 0 := by
  intro m; induction m with
  | zero =>
    intro V _ G _ hcard _
    let _ : IsEmpty V := Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp hcard)
    rw [forestPolynomial_of_isEmpty, map_one]; exact one_ne_zero
  | succ m ih =>
    intro V _ G _ hcard hmax
    classical
    have h1z_norm : 1 / 2 < ‖1 + z‖ := by
      have htri : 1 - ‖z‖ ≤ ‖(1 : ℂ) + z‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (-z)
        simpa [sub_neg_eq_add] using h
      linarith
    have h1z_ne : (1 : ℂ) + z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at h1z_norm; linarith
    by_cases hempty : IsEmpty V
    · rw [forestPolynomial_of_isEmpty, map_one]; exact one_ne_zero
    · rw [not_isEmpty_iff] at hempty
      by_cases hex0 : ∃ u : V, G.degree u = 0
      · obtain ⟨u, hu0⟩ := hex0
        have hiso : ∀ w, ¬ G.Adj u w := by
          intro w hw; have hmem : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr hw
          have hpos : 0 < (G.neighborFinset u).card := Finset.card_pos.mpr ⟨w, hmem⟩
          rw [G.card_neighborFinset_eq_degree, hu0] at hpos; omega
        let S : Set V := {x | x ≠ u}
        let _ : Fintype S := Fintype.ofFinite S
        let _ : DecidableRel (G.induce S).Adj := Classical.decRel _
        have hcardS : Fintype.card S ≤ m := by
          have hcompl : Fintype.card ({u}ᶜ : Set V) ≤ m := by
            rw [Fintype.card_compl_set]
            have hcard1 : ({u} : Set V).toFinset.card = 1 := by simp
            rw [Set.toFinset_card] at hcard1
            have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩; omega
          have heqv : S ≃ ({u}ᶜ : Set V) := Equiv.refl _
          simpa [Fintype.card_congr heqv] using hcompl
        rw [← forestPolynomial_induce_ne_of_forall_not_adj hiso]
        exact ih (G.induce S) hcardS ((maxDegree_induce_le G S).trans hmax)
      · by_cases hex1 : ∃ u : V, G.degree u = 1
        · obtain ⟨u, hu1⟩ := hex1
          obtain ⟨v, hadj, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hu1
          let _ : Fintype ({u}ᶜ : Set V) := Fintype.ofFinite _
          let _ : DecidableRel (G.induce ({u}ᶜ : Set V)).Adj := Classical.decRel _
          have hcardS : Fintype.card ({u}ᶜ : Set V) ≤ m := by
            rw [Fintype.card_compl_set]
            have hcard1 : ({u} : Set V).toFinset.card = 1 := by simp
            rw [Set.toFinset_card] at hcard1
            have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩; omega
          rw [forestPolynomial_eq_mul_induce_of_leaf hadj huniq, map_mul, map_add, map_one,
            Polynomial.aeval_X]
          exact mul_ne_zero h1z_ne
            (ih (G.induce ({u}ᶜ : Set V)) hcardS ((maxDegree_induce_le G _).trans hmax))
        · push Not at hex0 hex1
          have hreg : ∀ w : V, G.degree w = 2 := fun w ↦ by
            have hle := (G.degree_le_maxDegree w).trans hmax
            have h0 := hex0 w; have h1 := hex1 w; omega
          by_cases hconn : G.Connected
          · have hm3 : 3 ≤ Fintype.card V := by
              obtain ⟨u⟩ := hempty
              have hc2 : (G.neighborFinset u).card = 2 := by
                rw [G.card_neighborFinset_eq_degree, hreg u]
              obtain ⟨a, b, hab, hnb⟩ := Finset.card_eq_two.mp hc2
              have hau : G.Adj u a := (G.mem_neighborFinset u a).mp (by rw [hnb]; simp)
              have hbu : G.Adj u b := (G.mem_neighborFinset u b).mp (by rw [hnb]; simp)
              have hc3 : ({u, a, b} : Finset V).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_singleton]
                · exact Finset.notMem_singleton.mpr hab
                · simp [hau.ne, hbu.ne]
              exact hc3 ▸ Finset.card_le_univ ({u, a, b} : Finset V)
            rw [forestPolynomial_eq_of_connected_regular_two hconn hreg, map_mul, map_sub,
              map_pow, map_pow, map_add, map_one, Polynomial.aeval_X]
            refine mul_ne_zero h1z_ne (sub_ne_zero.mpr fun heq ↦ ?_)
            have hn_eq : ‖(1 + z) ^ (Fintype.card V - 1)‖ = ‖z ^ (Fintype.card V - 1)‖ :=
              congrArg norm heq
            rw [norm_pow, norm_pow] at hn_eq
            have hlt : ‖z‖ ^ (Fintype.card V - 1) < ‖1 + z‖ ^ (Fintype.card V - 1) :=
              pow_lt_pow_left₀ (hz.trans h1z_norm) (norm_nonneg z) (by omega)
            linarith
          · obtain ⟨u₀⟩ := hempty
            have hex_unreach : ∃ y : V, ¬ G.Reachable u₀ y := by
              by_contra hall; push Not at hall
              exact hconn ((connected_iff_exists_forall_reachable G).mpr ⟨u₀, hall⟩)
            obtain ⟨y₀, hy₀⟩ := hex_unreach
            let S : Set V := {x | G.Reachable u₀ x}
            let _ : Fintype S := Fintype.ofFinite S
            let _ : Fintype (Sᶜ : Set V) := Fintype.ofFinite _
            let _ : DecidableRel (G.induce S).Adj := Classical.decRel _
            let _ : DecidableRel (G.induce Sᶜ).Adj := Classical.decRel _
            have hno_cross : ∀ a ∈ S, ∀ b ∉ S, ¬ G.Adj a b :=
              fun _ ha _ hb hab ↦ hb (ha.trans hab.reachable)
            have hsum_card : Fintype.card S + Fintype.card (Sᶜ : Set V) = Fintype.card V :=
              Fintype.card_congr (Equiv.Set.sumCompl S) |>.symm.trans (Fintype.card_sum) |>.symm
            have hposS : 1 ≤ Fintype.card S :=
              Fintype.card_pos_iff.mpr ⟨⟨u₀, Reachable.refl u₀⟩⟩
            have hposSc : 1 ≤ Fintype.card (Sᶜ : Set V) :=
              Fintype.card_pos_iff.mpr ⟨⟨y₀, hy₀⟩⟩
            rw [G.forestPolynomial_eq_mul_induce_compl hno_cross, map_mul]
            exact mul_ne_zero
              (ih (G.induce S) (by omega) ((maxDegree_induce_le G S).trans hmax))
              (ih (G.induce Sᶜ) (by omega) ((maxDegree_induce_le G Sᶜ).trans hmax))

/-- Zero-free disk of radius `1 / 2` for `SimpleGraph.forestPolynomial` on all finite graphs of
maximum degree at most `2`. -/
theorem forestPolynomial_aeval_ne_zero_of_maxDegree_le_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hmax : G.maxDegree ≤ 2) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    Polynomial.aeval z G.forestPolynomial ≠ 0 :=
  forestPolynomial_ne_zero_maxDegree_two_aux hz (Fintype.card V) G le_rfl hmax

end MaxDegreeTwo

end Papers.arxiv_2505_04366
