module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats Vroon, Hans L. Bodlaender, "On Stable
   Cutsets in General and Minimum Degree Constrained Graphs", arXiv:2510.09432v1,
   https://arxiv.org/abs/2510.09432v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized.Kernelization
public import Papers.arxiv_2510_09432.MinDegLinear

import CslibFrontier.Computability.Complexity.FineGrained.ExhaustiveSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.3: Kernelization and Fixed-Parameter Tractability for `δ ≥ n / 2 - k`

This module formalizes Section 5.3 of Vroon and Bodlaender (`arXiv:2510.09432`,
`scsminimumdegreecn.tex:110-152`):

* Distance-2 seeding characterization `hasStableCutset_iff_exists_distTwo_seedAB` on connected
  finite graphs (`scsminimumdegreecn.tex:114`).
* **Claim 21** (`clm:kernSetSizes`, `L116-118`) and **Claim 22** (`clm:kernAnnotatedWithOne`,
  `L129-131`): set-size bounds on `X, Y, F` and lower bound `n / 2 - 3k + t + 2` on
  singleton-annotated vertices after `applyRules G (seedAB u v)`.
* **Theorem 23** (`scsminimumdegreecn.tex:142-152`):
  - Beigel–Eppstein `(3, 2)`-CSP kernel bound `kern_reduced_32CSP_vars_le` reducing every distance-2
    seeded `(3, 2)`-CSP to at most `4k - 3` variables (`0` variables when `t > 4k - 3`);
  - Multi-tape Turing-machine fixed-parameter tractability and kernelization
    `StableCutsetHalfMinusK_mem_FPT_and_hasKernel` (`∈ Cslib.Complexity.FPT` and
    `Cslib.Complexity.HasKernel`).
-/

public section

namespace Papers.arxiv_2510_09432

open PaperLib
open Cslib.Logic.PL Turing.MultiTapeTM

section KernelizationClaims

variable {V : Type*} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]

/-- Distance-2 seeding characterization (`scsminimumdegreecn.tex:114`): in any connected finite
graph `G`, `G` admits a stable cutset iff there exists a non-adjacent distinct pair `(u, v)` at
distance `2` (`(commonNeigh G u v).Nonempty`) such that `HasAnnotatedSCS G (seedAB u v)` holds. -/
theorem hasStableCutset_iff_exists_distTwo_seedAB (hG : G.Connected) :
    PaperLib.SimpleGraph.HasStableCutset G ↔
      ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ (commonNeigh G u v).Nonempty ∧
        HasAnnotatedSCS G (seedAB u v) := by
  rw [hasStableCutset_iff_hasAnnotatedSCS_full hG]
  constructor
  · rintro ⟨ℓ, hℓ⟩
    classical
    obtain ⟨a₀, ha₀⟩ := hℓ.exists_A
    obtain ⟨b₀, hb₀⟩ := hℓ.exists_B
    obtain ⟨p₀⟩ := hG.preconnected a₀ b₀
    have hex_len : ∃ n : ℕ, ∃ (a b : V) (p : G.Walk a b),
        p.length = n ∧ ℓ a = .A ∧ ℓ b = .B := ⟨p₀.length, a₀, b₀, p₀, rfl, ha₀, hb₀⟩
    let L := Nat.find hex_len
    obtain ⟨a, b, p, hpL, ha, hb⟩ := Nat.find_spec hex_len
    have hmin : ∀ {x y : V} (q : G.Walk x y), ℓ x = .A → ℓ y = .B → L ≤ q.length :=
      fun q hx hy ↦ Nat.find_le ⟨_, _, q, rfl, hx, hy⟩
    rcases p with _ | ⟨hadj1, p1⟩
    · exact SCSLabel.noConfusion (ha.symm.trans hb)
    · rename_i s
      have hls : ℓ s = .S := by
        cases hls' : ℓ s
        · have hlt := hmin p1 hls' hb
          simp only [_root_.SimpleGraph.Walk.length_cons] at hpL; omega
        · have hc := hℓ.adj_compatible hadj1
          rw [ha, hls'] at hc; simp at hc
        · rfl
      rcases p1 with _ | ⟨hadj2, p2⟩
      · exact SCSLabel.noConfusion (hls.symm.trans hb)
      · rename_i w
        have hlw : ℓ w = .B := by
          cases hlw' : ℓ w
          · have hlt := hmin p2 hlw' hb
            simp only [_root_.SimpleGraph.Walk.length_cons] at hpL; omega
          · rfl
          · have hc := hℓ.adj_compatible hadj2
            rw [hls, hlw'] at hc; simp at hc
        have haw : a ≠ w := fun h ↦ by subst h; exact SCSLabel.noConfusion (ha.symm.trans hlw)
        have hnadj_aw : ¬ G.Adj a w := fun hadj ↦ by
          have hc := hℓ.adj_compatible hadj
          rw [ha, hlw] at hc; simp at hc
        have hsC : s ∈ commonNeigh G a w := Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset a s).mpr hadj1, (G.mem_neighborFinset w s).mpr hadj2.symm⟩
        refine ⟨a, w, haw, hnadj_aw, ⟨s, hsC⟩, ℓ, fun z ↦ ?_, hℓ.adj_compatible,
          hℓ.exists_A, hℓ.exists_B, hℓ.exists_S⟩
        by_cases hzw : z = w
        · subst hzw; simp [hlw]
        · by_cases hza : z = a
          · subst hza; rw [seedAB_left haw]; simp [ha]
          · rw [seedAB_of_ne hza hzw]; exact mem_fullAnnotation _ _
  · rintro ⟨u, v, _, _, _, ℓ, hℓ⟩
    exact ⟨ℓ, fun _ ↦ mem_fullAnnotation _ _, hℓ.adj_compatible,
      hℓ.exists_A, hℓ.exists_B, hℓ.exists_S⟩

/-- **Claim 21** (`clm:kernSetSizes`, `scsminimumdegreecn.tex:116-118`): under
`δ ≥ n / 2 - k` (including exact `δ = n / 2 - k`), for any non-adjacent distinct pair `(u, v)`
with `r = (commonNeigh G u v).card`,
`|X| ≥ n / 2 - k - r`, `|Y| ≥ n / 2 - k - r`, and `|F| ≤ 2k + r - 2`. -/
theorem kern_set_sizes {k : ℕ}
    (hdeg : (Fintype.card V : ℝ) / 2 - (k : ℝ) ≤ (G.minDegree : ℝ))
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    (Fintype.card V : ℝ) / 2 - (k : ℝ) - ((commonNeigh G u v).card : ℝ) ≤
        ((setX G u v).card : ℝ) ∧
      (Fintype.card V : ℝ) / 2 - (k : ℝ) - ((commonNeigh G u v).card : ℝ) ≤
        ((setY G u v).card : ℝ) ∧
      ((setF G u v).card : ℝ) ≤ 2 * (k : ℝ) + ((commonNeigh G u v).card : ℝ) - 2 := by
  obtain ⟨hXu, hYv, htot⟩ := card_partition_nonadj G hne hnadj
  have hdu : (G.minDegree : ℝ) ≤ (G.degree u : ℝ) := Nat.cast_le.mpr (G.minDegree_le_degree u)
  have hdv : (G.minDegree : ℝ) ≤ (G.degree v : ℝ) := Nat.cast_le.mpr (G.minDegree_le_degree v)
  have hXu_r : ((setX G u v).card : ℝ) + ((commonNeigh G u v).card : ℝ) = (G.degree u : ℝ) := by
    exact_mod_cast hXu
  have hYv_r : ((setY G u v).card : ℝ) + ((commonNeigh G u v).card : ℝ) = (G.degree v : ℝ) := by
    exact_mod_cast hYv
  have htot_r : 2 + ((commonNeigh G u v).card : ℝ) + ((setX G u v).card : ℝ) +
      ((setY G u v).card : ℝ) + ((setF G u v).card : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast htot
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Claim 22** (`clm:kernAnnotatedWithOne`, `scsminimumdegreecn.tex:129-131`): under
`δ ≥ n / 2 - k`, for `s ∈ commonNeigh G u v` and `t = (setF G u v \ G.neighborFinset s).card`
(number of vertices of `F` not adjacent to `s`), when `applyRules G (seedAB u v)` has no empty
domain, at least `n / 2 - 3k + t + 2` vertices are annotated with one possible label. -/
theorem kern_card_singleton_annotated {k : ℕ}
    (hdeg : (Fintype.card V : ℝ) / 2 - (k : ℝ) ≤ (G.minDegree : ℝ))
    {u v s : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (hs : s ∈ commonNeigh G u v)
    (hne_p : ∀ w : V, applyRules G (seedAB u v) w ≠ ∅) :
    let t := (setF G u v \ G.neighborFinset s).card
    (Fintype.card V : ℝ) / 2 - 3 * (k : ℝ) + (t : ℝ) + 2 ≤
      ((Finset.univ.filter fun w ↦ (applyRules G (seedAB u v) w).card = 1).card : ℝ) := by
  intro t
  obtain ⟨hpu, hpv, hps, _, _, _, hXY1⟩ := applyRules_seedAB_props G hne hnadj hne_p
  have hdeg_s := degree_commonNeigh_decomp G hne hnadj hne_p hs
  have hF_split : (setF G u v \ G.neighborFinset s).card +
      (G.neighborFinset s ∩ setF G u v).card = (setF G u v).card := by
    rw [Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter (setF G u v) (G.neighborFinset s)
  have ⟨_, _, hF_le⟩ := kern_set_sizes G hdeg hne hnadj
  let S1 := ({u, v} ∪ commonNeigh G u v) ∪ (G.neighborFinset s ∩ (setX G u v ∪ setY G u v))
  have hS1_sub : S1 ⊆ Finset.univ.filter fun w ↦ (applyRules G (seedAB u v) w).card = 1 := by
    intro w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
    simp only [S1, Finset.mem_union] at hw
    rcases hw with (hwuv | hwC) | hwXY
    · rcases (by simpa using hwuv : w = u ∨ w = v) with rfl | rfl
      · rw [hpu]; rfl
      · rw [hpv]; rfl
    · rw [hps w hwC]; rfl
    · exact hXY1 s hs w hwXY
  have hd_uv_C : Disjoint ({u, v} : Finset V) (commonNeigh G u v) := by
    rw [Finset.disjoint_left]
    intro w hw hwC
    rcases (by simpa using hw : w = u ∨ w = v) with rfl | rfl
    · exact G.notMem_neighborFinset_self w (Finset.mem_inter.mp hwC).1
    · exact G.notMem_neighborFinset_self w (Finset.mem_inter.mp hwC).2
  have hd_uvC_XY : Disjoint ({u, v} ∪ commonNeigh G u v)
      (G.neighborFinset s ∩ (setX G u v ∪ setY G u v)) := by
    rw [Finset.disjoint_left]
    intro w hw hwXY
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hwXY).2 with hwX | hwY
    · rcases Finset.mem_union.mp hw with hwuv | hwC
      · have hwu := (G.mem_neighborFinset u w).mp (Finset.mem_sdiff.mp hwX).1
        rcases (by simpa using hwuv : w = u ∨ w = v) with rfl | rfl
        · exact G.ne_of_adj hwu rfl
        · exact hnadj hwu
      · exact (Finset.mem_sdiff.mp hwX).2 hwC
    · rcases Finset.mem_union.mp hw with hwuv | hwC
      · have hwv := (G.mem_neighborFinset v w).mp (Finset.mem_sdiff.mp hwY).1
        rcases (by simpa using hwuv : w = u ∨ w = v) with rfl | rfl
        · exact hnadj hwv.symm
        · exact G.ne_of_adj hwv rfl
      · exact (Finset.mem_sdiff.mp hwY).2 hwC
  have hS1_card : S1.card =
      2 + (commonNeigh G u v).card + (G.neighborFinset s ∩ (setX G u v ∪ setY G u v)).card := by
    dsimp only [S1]
    rw [Finset.card_union_of_disjoint hd_uvC_XY, Finset.card_union_of_disjoint hd_uv_C,
      Finset.card_pair hne]
  have hmin_s : (G.minDegree : ℝ) ≤ (G.degree s : ℝ) := Nat.cast_le.mpr (G.minDegree_le_degree s)
  have hS1_le : (S1.card : ℝ) ≤
      ((Finset.univ.filter fun w ↦ (applyRules G (seedAB u v) w).card = 1).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hS1_sub)
  have hdeg_s_r : (G.degree s : ℝ) =
      2 + ((G.neighborFinset s ∩ (setX G u v ∪ setY G u v)).card : ℝ) +
        ((G.neighborFinset s ∩ setF G u v).card : ℝ) := by exact_mod_cast hdeg_s
  have hF_split_r : (t : ℝ) + ((G.neighborFinset s ∩ setF G u v).card : ℝ) =
      ((setF G u v).card : ℝ) := by exact_mod_cast hF_split
  have hS1_r : (S1.card : ℝ) = 2 + ((commonNeigh G u v).card : ℝ) +
      ((G.neighborFinset s ∩ (setX G u v ∪ setY G u v)).card : ℝ) := by exact_mod_cast hS1_card
  linarith

/-- **Theorem 23 (Beigel–Eppstein `(3, 2)`-CSP Kernel Size Bound)**
(`scsminimumdegreecn.tex:142-152`): under `δ ≥ n / 2 - k`, for any distance-2 pair `(u, v)` with
common neighbor `s ∈ commonNeigh G u v` where `p = applyRules G (seedAB u v)` has no empty domain,
eliminating all `≤ 2`-valued variables via Lemma 4 (`BinaryCSP.eliminateLeTwoVars`) produces an
equivalent `(3, 2)`-CSP with at most `4 * k - 3` variables (`0` variables when `t > 4k - 3`, and at
most `t ≤ 4k - 3` variables otherwise). -/
theorem kern_reduced_32CSP_vars_le {k : ℕ}
    (hdeg : (Fintype.card V : ℝ) / 2 - (k : ℝ) ≤ (G.minDegree : ℝ))
    {u v s : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (hs : s ∈ commonNeigh G u v)
    (hne_p : ∀ w : V, applyRules G (seedAB u v) w ≠ ∅) :
    let p := applyRules G (seedAB u v)
    let J := (annotationTo32CSP G p).eliminateLeTwoVars
    J.IsATwoCSP 3 ∧ (J.Satisfiable ↔ (annotationTo32CSP G p).Satisfiable) ∧
      J.vars.card ≤ 4 * k - 3 := by
  intro p J
  refine ⟨BinaryCSP.isATwoCSP_eliminateLeTwoVars (isATwoCSP_annotationTo32CSP G p),
    (annotationTo32CSP G p).satisfiable_eliminateLeTwoVars_iff, ?_⟩
  rw [BinaryCSP.vars_eliminateLeTwoVars, annotationTo32CSP_vars, annotationTo32CSP_domain]
  let t := (setF G u v \ G.neighborFinset s).card
  obtain ⟨hpu, hpv, hps, _, hnB_X, hnA_Y, _⟩ := applyRules_seedAB_props G hne hnadj hne_p
  by_cases ht_gt : (4 : ℝ) * (k : ℝ) - 3 < (t : ℝ)
  · have hall2 : ∀ w : V, (p w).card ≤ 2 := by
      intro w
      by_cases hw2 : (p w).card ≤ 2
      · exact hw2
      · exfalso
        let U1 := Finset.univ.filter fun z ↦ (p z).card = 1
        have hU1 := kern_card_singleton_annotated G hdeg hne hnadj hs hne_p
        have hwnU1 : w ∉ U1 := fun hm ↦ by have := (Finset.mem_filter.mp hm).2; omega
        have hrest_card : ((Finset.univ \ U1).erase w).card + 1 + U1.card = Fintype.card V := by
          have hwm : w ∈ Finset.univ \ U1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwnU1⟩
          rw [Finset.card_erase_of_mem hwm, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨w, hwm⟩),
            Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U1), Finset.card_univ]
        have hrest_r : (((Finset.univ \ U1).erase w).card : ℝ) + 1 + (U1.card : ℝ) =
            (Fintype.card V : ℝ) := by exact_mod_cast hrest_card
        have hdw_r : (Fintype.card V : ℝ) / 2 - (k : ℝ) ≤ ((G.neighborFinset w).card : ℝ) :=
          hdeg.trans (Nat.cast_le.mpr (G.minDegree_le_degree w))
        have hnot_sub : ¬ (G.neighborFinset w ⊆ (Finset.univ \ U1).erase w) := by
          intro hsub
          have hle : ((G.neighborFinset w).card : ℝ) ≤ (((Finset.univ \ U1).erase w).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub)
          linarith
        have hex_z : ∃ z ∈ G.neighborFinset w, z ∈ U1 := by
          by_contra hno; push Not at hno
          exact hnot_sub fun z hz ↦ Finset.mem_erase.mpr
            ⟨(G.ne_of_adj ((G.mem_neighborFinset w z).mp hz)).symm,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hno z hz⟩⟩
        obtain ⟨z, hzw, hzU1⟩ := hex_z
        have hle2 := card_le_two_of_adj_singleton G
          ((G.mem_neighborFinset w z).mp hzw).symm (Finset.mem_filter.mp hzU1).2
        exact hw2 hle2
    have hempty : (Finset.univ.filter fun v ↦ 2 < (p v).card) = ∅ := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_lt]; exact hall2 w
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  · have ht_le : t ≤ 4 * k - 3 := by
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        subst hk_eq
        have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        push_cast at ht_gt; linarith
      have : (t : ℝ) ≤ ((4 * k - 3 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; linarith
      exact Nat.cast_le.mp this
    have hsub_t : (Finset.univ.filter fun w ↦ 2 < (p w).card) ⊆
        setF G u v \ G.neighborFinset s := by
      intro w hw
      have hw3 : 2 < (p w).card := (Finset.mem_filter.mp hw).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hnotF ↦ ?_⟩,
        fun hsw ↦ ?_⟩
      · simp only [Finset.mem_union] at hnotF
        rcases hnotF with ((hwuv | hwX) | hwY) | hwC
        · rcases (by simpa using hwuv : w = u ∨ w = v) with rfl | rfl
          · change 2 < (applyRules G (seedAB w v) w).card at hw3
            rw [hpu, Finset.card_singleton] at hw3; omega
          · change 2 < (applyRules G (seedAB u w) w).card at hw3
            rw [hpv, Finset.card_singleton] at hw3; omega
        · have hle2 : (p w).card ≤ 2 := (Finset.card_le_card (Finset.subset_erase.mpr
            ⟨Finset.subset_univ _, hnB_X w hwX⟩)).trans (by decide)
          omega
        · have hle2 : (p w).card ≤ 2 := (Finset.card_le_card (Finset.subset_erase.mpr
            ⟨Finset.subset_univ _, hnA_Y w hwY⟩)).trans (by decide)
          omega
        · change 2 < (applyRules G (seedAB u v) w).card at hw3
          rw [hps w hwC, Finset.card_singleton] at hw3; omega
      · have hs1 : (applyRules G (seedAB u v) s).card = 1 := by
          rw [hps s hs, Finset.card_singleton]
        have hle2 : (p w).card ≤ 2 :=
          card_le_two_of_adj_singleton G ((G.mem_neighborFinset s w).mp hsw) hs1
        omega
    exact (Finset.card_le_card hsub_t).trans ht_le

end KernelizationClaims

/-! ### Parameterized Complexity & Kernelization of `δ ≥ n / 2 - k` on `Cslib.Complexity.Graph × ℕ`
-/

/-- Encoding of parameterized `(Graph, k)` instances. -/
abbrev encGraphParam : Cslib.Complexity.Graph × ℕ ↪ List Bool :=
  encPair Cslib.Complexity.encGraph encNat

/-- Parameterized language of `(G, k)` pairs with `n ≤ 2 * (δ + k)` (`δ ≥ n / 2 - k`) and
`G ∈ StableCutset`. -/
def StableCutsetHalfMinusK : Set (Cslib.Complexity.Graph × ℕ) :=
  {gk | Graph.numVertices gk.1 ≤ 2 * (Graph.minDeg gk.1 + gk.2) ∧ gk.1 ∈ StableCutset}

private def hasHalfMinusKBool (gk : Cslib.Complexity.Graph × ℕ) : Bool :=
  let V := gk.1.distinctVertices
  V.all fun u ↦ decide (V.length ≤ 2 * ((V.countP fun w ↦ gk.1.adjBool u w) + gk.2))

@[fun_prop]
private theorem computableInPolyTime_hasHalfMinusKBool :
    ComputableInPolyTime hasHalfMinusKBool encGraphParam encBool := by
  have hV : ComputableInPolyTime (fun gk : Cslib.Complexity.Graph × ℕ ↦ gk.1.distinctVertices)
      encGraphParam (encList encNat) :=
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp
      (ComputableInPolyTime.fst Cslib.Complexity.encGraph encNat)
  have hgk := ComputableInPolyTime.fst encGraphParam encNat
  have hlen_bin : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ p.1.1.distinctVertices.length)
      (encPair encGraphParam encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp'
      ((ComputableInPolyTime.length_list encNat).comp' (hV.comp' hgk))
  have hadj_q : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ ↦ q.1.1.1.adjBool q.1.2 q.2)
      (encPair (encPair encGraphParam encNat) encNat) encBool := by
    unfold encGraphParam; fun_prop
  have hdeg_bin : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
        p.1.1.distinctVertices.countP fun w ↦ p.1.1.adjBool p.2 w)
      (encPair encGraphParam encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp'
      (ComputableInPolyTime.countPWithInput (hV.comp' hgk) hadj_q)
  unfold hasHalfMinusKBool
  refine ComputableInPolyTime.allWithInput hV ?_
  have hk_bin : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ p.1.2)
      (encPair encGraphParam encNat) encNat := by unfold encGraphParam; fun_prop
  exact ComputableInPolyTime.binary_le' hlen_bin
    (ComputableInPolyTime.binary_mul' (.const 2)
      (ComputableInPolyTime.binary_add' hdeg_bin hk_bin))

private theorem hasHalfMinusKBool_eq_true_iff (gk : Cslib.Complexity.Graph × ℕ) :
    hasHalfMinusKBool gk = true ↔
      Graph.numVertices gk.1 ≤ 2 * (Graph.minDeg gk.1 + gk.2) := by
  rcases gk with ⟨G, k⟩
  simp only [hasHalfMinusKBool, List.all_eq_true, decide_eq_true_eq]
  have hdeg_eq : ∀ (u : ℕ) (hu : u ∈ G.distinctVertices),
      (G.distinctVertices.countP fun w ↦ G.adjBool u w) =
        G.induced.degree ⟨u, G.mem_distinctVertices.mp hu⟩ := by
    intro u hu
    let u' : {w // w ∈ G.vertices} := ⟨u, G.mem_distinctVertices.mp hu⟩
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (G.nodup_distinctVertices.filter _)]
    have hcard_map : (G.induced.neighborFinset u').card =
        ((G.induced.neighborFinset u').map (Function.Embedding.subtype _)).card :=
      (Finset.card_map _).symm
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, hcard_map]
    congr 1; ext w
    simp only [List.mem_toFinset, List.mem_filter, G.mem_distinctVertices, G.adjBool_eq_true_iff,
      Finset.mem_map, Function.Embedding.coe_subtype, _root_.SimpleGraph.mem_neighborFinset,
      Cslib.Complexity.Graph.induced_adj]
    exact ⟨fun ⟨hwV, hadj⟩ ↦ ⟨⟨w, hwV⟩, hadj, rfl⟩,
      fun ⟨⟨w', hw'V⟩, hadj, heq⟩ ↦ by subst heq; exact ⟨hw'V, hadj⟩⟩
  by_cases hV : G.distinctVertices = []
  · have hnum : Graph.numVertices G = 0 := by change G.distinctVertices.length = 0; simp [hV]
    simp [hnum, hV]
  · obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil G.distinctVertices hV
    have _ : Nonempty {w // w ∈ G.vertices} := ⟨⟨u₀, G.mem_distinctVertices.mp hu₀⟩⟩
    obtain ⟨v_min, hv_min⟩ := G.induced.exists_minimal_degree_vertex
    constructor
    · intro hall
      have hv_DV : v_min.1 ∈ G.distinctVertices := G.mem_distinctVertices.mpr v_min.2
      have h1 := hall v_min.1 hv_DV
      rwa [hdeg_eq v_min.1 hv_DV, ← hv_min] at h1
    · intro hle u hu
      rw [hdeg_eq u hu]
      exact hle.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right
        (G.induced.minDegree_le_degree _) k))

private def reachStep (G : Cslib.Complexity.Graph) (s : List ℕ) : List ℕ :=
  G.distinctVertices.filter fun w ↦
    (s.any fun u ↦ decide (u = w)) || (s.any fun u ↦ G.adjBool u w)

private def reachAll (G : Cslib.Complexity.Graph) : List ℕ :=
  (reachStep G)^[G.distinctVertices.length + 1] (G.distinctVertices.take 1)

private def isDisconnectedNontrivial (G : Cslib.Complexity.Graph) : Bool :=
  decide (2 ≤ G.distinctVertices.length) &&
    !(G.distinctVertices.all fun w ↦ (reachAll G).any fun u ↦ decide (u = w))

@[fun_prop]
private theorem computableInPolyTime_isDisconnectedNontrivial :
    ComputableInPolyTime isDisconnectedNontrivial Cslib.Complexity.encGraph encBool := by
  have hV := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hlen := (ComputableInPolyTime.length_list encNat).comp hV
  have hreach : ComputableInPolyTime reachAll Cslib.Complexity.encGraph (encList encNat) := by
    have hn : ComputableInPolyTime
        (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length + 1)
        Cslib.Complexity.encGraph encUnary := by fun_prop
    have hinit : ComputableInPolyTime
        (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.take 1)
        Cslib.Complexity.encGraph (encList encNat) :=
      ComputableInPolyTime.listTakeWithInput hV (ComputableInPolyTime.const 1)
    have hstep : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × List ℕ ↦ reachStep p.1 p.2)
        (encPair Cslib.Complexity.encGraph (encList encNat)) (encList encNat) := by
      unfold reachStep
      exact ComputableInPolyTime.filterWithInput (hV.comp (ComputableInPolyTime.fst _ _))
        (by fun_prop)
    exact ComputableInPolyTime.iterateWith .id' hn hinit hstep hV.polyBounded_length fun G i _ ↦ by
      apply length_encList_sublist encNat
      cases i
      · simp only [Function.iterate_zero_apply]; exact List.take_sublist 1 G.distinctVertices
      · simp only [Function.iterate_succ_apply', reachStep]; exact List.filter_sublist
  unfold isDisconnectedNontrivial
  refine ComputableInPolyTime.bool_and' (by fun_prop) (ComputableInPolyTime.bool_not.comp ?_)
  exact ComputableInPolyTime.allWithInput hV
    (ComputableInPolyTime.anyWithInput (hreach.comp (ComputableInPolyTime.fst _ _)) (by fun_prop))

private theorem isDisconnectedNontrivial_eq_true_iff (G : Cslib.Complexity.Graph)
    (h2 : 2 ≤ G.distinctVertices.length) :
    isDisconnectedNontrivial G = true ↔ ¬ G.induced.Connected := by
  have h0_lt : 0 < G.distinctVertices.length := by omega
  let u₀_val := G.distinctVertices[0]
  have hu₀_mem : u₀_val ∈ G.distinctVertices := List.getElem_mem h0_lt
  let u₀ : {w // w ∈ G.vertices} := ⟨u₀_val, G.mem_distinctVertices.mp hu₀_mem⟩
  have htake1 : G.distinctVertices.take 1 = [u₀_val] := by
    rcases h : G.distinctVertices with _ | ⟨a, as⟩
    · simp [h] at h0_lt
    · simp [u₀_val, h]
  have hsub_iter : ∀ n : ℕ, ((reachStep G)^[n] [u₀_val]).toFinset ⊆
      ((reachStep G)^[n + 1] [u₀_val]).toFinset := by
    intro n w hw
    rw [List.mem_toFinset] at hw ⊢
    rw [Function.iterate_succ_apply']
    have hwDV : w ∈ G.distinctVertices := by
      cases n with
      | zero => simp only [Function.iterate_zero_apply,
        List.mem_singleton] at hw; exact hw ▸ hu₀_mem
      | succ m =>
        rw [Function.iterate_succ_apply'] at hw; exact (List.mem_filter.mp hw).1
    exact List.mem_filter.mpr ⟨hwDV, by
      rw [Bool.or_eq_true]
      exact Or.inl (List.any_eq_true.mpr ⟨w, hw, decide_eq_true rfl⟩)⟩
  have hsub_DV : ∀ n : ℕ, ((reachStep G)^[n] [u₀_val]).toFinset ⊆
      G.distinctVertices.toFinset := by
    intro n w hw
    rw [List.mem_toFinset] at hw ⊢
    cases n with
    | zero => simp only [Function.iterate_zero_apply, List.mem_singleton] at hw; exact hw ▸ hu₀_mem
    | succ m => rw [Function.iterate_succ_apply'] at hw; exact (List.mem_filter.mp hw).1
  have hfixed_toFinset :
      ((reachStep G)^[G.distinctVertices.length + 2] [u₀_val]).toFinset =
        ((reachStep G)^[G.distinctVertices.length + 1] [u₀_val]).toFinset := by
    let C (n : ℕ) : ℕ := ((reachStep G)^[n] [u₀_val]).toFinset.card
    have hCle (n : ℕ) : C n ≤ G.distinctVertices.length :=
      (Finset.card_le_card (hsub_DV n)).trans (List.toFinset_card_le _)
    have hCmono (n : ℕ) : C n ≤ C (n + 1) := Finset.card_le_card (hsub_iter n)
    have hex_eq : ∃ m ≤ G.distinctVertices.length, C (m + 1) = C m := by
      by_contra hno; push Not at hno
      have hgrow : ∀ m ≤ G.distinctVertices.length + 1, m ≤ C m := by
        intro m hm; induction m with
        | zero => exact Nat.zero_le _
        | succ m ih =>
          have hlt : C m < C (m + 1) := lt_of_le_of_ne (hCmono m) (hno m (by omega)).symm
          have := ih (by omega); omega
      have := hgrow (G.distinctVertices.length + 1) le_rfl
      have := hCle (G.distinctVertices.length + 1); omega
    obtain ⟨m, hm, hCm⟩ := hex_eq
    have heq_fin : ∀ r ≥ m, ((reachStep G)^[r + 1] [u₀_val]).toFinset =
        ((reachStep G)^[r + 2] [u₀_val]).toFinset := by
      have hbase_fin : ((reachStep G)^[m + 1] [u₀_val]).toFinset =
          ((reachStep G)^[m] [u₀_val]).toFinset :=
        (Finset.eq_of_subset_of_card_le (hsub_iter m) hCm.le).symm
      have hstep_congr : ∀ s₁ s₂ : List ℕ, s₁.toFinset = s₂.toFinset →
          reachStep G s₁ = reachStep G s₂ := by
        intro s₁ s₂ hs
        have hmem_eq : ∀ u : ℕ, (u ∈ s₁) ↔ (u ∈ s₂) := fun u ↦ by
          rw [← List.mem_toFinset, hs, List.mem_toFinset]
        simp only [reachStep]
        refine List.filter_congr fun w _ ↦ ?_
        congr 1 <;> apply Bool.eq_iff_iff.mpr <;>
          simp only [List.any_eq_true, hmem_eq]
      have hbase_step : (reachStep G)^[m + 2] [u₀_val] = (reachStep G)^[m + 1] [u₀_val] := by
        conv_lhs => rw [show m + 2 = (m + 1) + 1 by omega, Function.iterate_succ_apply']
        conv_rhs => rw [Function.iterate_succ_apply']
        exact hstep_congr _ _ hbase_fin
      intro r hr
      induction r, hr using Nat.le_induction with
      | base => exact congrArg List.toFinset hbase_step.symm
      | succ r _ ih =>
        conv_lhs => rw [Function.iterate_succ_apply']
        conv_rhs => rw [show (r + 1) + 2 = (r + 2) + 1 by omega, Function.iterate_succ_apply']
        rw [hstep_congr _ _ ih]
    exact (heq_fin G.distinctVertices.length hm).symm
  have hmem_reachAll : ∀ w : {x // x ∈ G.vertices},
      w.1 ∈ reachAll G ↔ G.induced.Reachable u₀ w := by
    intro w
    rw [reachAll, htake1]
    constructor
    · have hsnd : ∀ n : ℕ, ∀ x : {y // y ∈ G.vertices},
          x.1 ∈ (reachStep G)^[n] [u₀_val] → G.induced.Reachable u₀ x := by
        intro n; induction n with
        | zero =>
          intro x hx; simp only [Function.iterate_zero_apply, List.mem_singleton] at hx
          have : x = u₀ := Subtype.ext hx
          subst this; exact .refl u₀
        | succ n ih =>
          intro x hx; rw [Function.iterate_succ_apply'] at hx
          obtain ⟨_, hcond⟩ := List.mem_filter.mp hx
          rw [Bool.or_eq_true] at hcond
          rcases hcond with hany1 | hany2
          · obtain ⟨u, hu, huw⟩ := List.any_eq_true.mp hany1
            have hux : u = x.1 := decide_eq_true_iff.mp huw
            rw [hux] at hu; exact ih x hu
          · obtain ⟨u, hu, hadjB⟩ := List.any_eq_true.mp hany2
            have huV : u ∈ G.vertices := G.mem_distinctVertices.mp
              (List.mem_toFinset.mp (hsub_DV n (List.mem_toFinset.mpr hu)))
            exact (ih ⟨u, huV⟩ hu).trans
              ((Cslib.Complexity.Graph.induced_adj.mpr
                ((G.adjBool_eq_true_iff u x.1).mp hadjB)).reachable)
      exact hsnd _ w
    · rintro ⟨p⟩
      have hu₀_in : u₀.1 ∈ (reachStep G)^[G.distinctVertices.length + 1] [u₀_val] := by
        have h0 : u₀.1 ∈ ((reachStep G)^[0] [u₀_val]).toFinset := by simp [u₀]
        have hmono : ∀ n : ℕ, u₀.1 ∈ ((reachStep G)^[n] [u₀_val]).toFinset := by
          intro n; induction n with
          | zero => exact h0
          | succ n ih => exact hsub_iter n ih
        exact List.mem_toFinset.mp (hmono _)
      have hwalk : ∀ {x y : {z // z ∈ G.vertices}}, G.induced.Walk x y →
          x.1 ∈ (reachStep G)^[G.distinctVertices.length + 1] [u₀_val] →
          y.1 ∈ (reachStep G)^[G.distinctVertices.length + 1] [u₀_val] := by
        intro x y q hxin
        induction q with
        | nil => exact hxin
        | @cons a b c hadj _ ih =>
          apply ih
          have hb_next : b.1 ∈ (reachStep G)^[G.distinctVertices.length + 2] [u₀_val] := by
            rw [Function.iterate_succ_apply']
            refine List.mem_filter.mpr ⟨G.mem_distinctVertices.mpr b.2, ?_⟩
            rw [Bool.or_eq_true]
            exact Or.inr (List.any_eq_true.mpr
              ⟨a.1, hxin, (G.adjBool_eq_true_iff a.1 b.1).mpr hadj⟩)
          exact List.mem_toFinset.mp (hfixed_toFinset ▸ List.mem_toFinset.mpr hb_next)
      exact hwalk p hu₀_in
  simp only [isDisconnectedNontrivial, h2, decide_true, Bool.true_and, Bool.not_eq_true']
  rw [← not_iff_not, Bool.not_eq_false, not_not]
  simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  · intro hall
    have _ : Nonempty {w // w ∈ G.vertices} := ⟨u₀⟩
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨u₁, hu₁, heq₁⟩ := hall x.1 (G.mem_distinctVertices.mpr x.2)
    obtain ⟨u₂, hu₂, heq₂⟩ := hall y.1 (G.mem_distinctVertices.mpr y.2)
    rw [heq₁] at hu₁; rw [heq₂] at hu₂
    exact ((hmem_reachAll x).mp hu₁).symm.trans ((hmem_reachAll y).mp hu₂)
  · intro hconn w hwDV
    let w' : {x // x ∈ G.vertices} := ⟨w, G.mem_distinctVertices.mp hwDV⟩
    exact ⟨w, (hmem_reachAll w').mpr (hconn.preconnected u₀ w'), rfl⟩

private theorem hasStableCutset_of_disconnected_nontrivial (G : Cslib.Complexity.Graph)
    (h2 : 2 ≤ G.distinctVertices.length) (hdisc : ¬ G.induced.Connected) :
    G ∈ StableCutset := by
  rw [mem_StableCutset_iff]
  have h0_lt : 0 < G.distinctVertices.length := by omega
  let u₀ : {w // w ∈ G.vertices} :=
    ⟨G.distinctVertices[0], G.mem_distinctVertices.mp (List.getElem_mem h0_lt)⟩
  have hnot_all : ∃ v : {w // w ∈ G.vertices}, ¬ G.induced.Reachable u₀ v := by
    by_contra hall; push Not at hall
    have _ : Nonempty {w // w ∈ G.vertices} := ⟨u₀⟩
    exact hdisc ⟨fun x y ↦ (hall x).symm.trans (hall y)⟩
  obtain ⟨v₀, hv₀⟩ := hnot_all
  refine ⟨∅, by simp, PaperLib.SimpleGraph.isCutset_iff_exists_separation.mpr ?_⟩
  refine ⟨{w | G.induced.Reachable u₀ w}, {w | ¬ G.induced.Reachable u₀ w},
    ⟨u₀, .refl u₀⟩, ⟨v₀, hv₀⟩, Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1, ?_, ?_⟩
  · ext w; simp [em]
  · intro a ha b hb hadj; exact hb (ha.trans hadj.reachable)

private def maskLabel (mask j : ℕ) : ℕ :=
  if mask.testBit (2 * j) then 0 else if mask.testBit (2 * j + 1) then 1 else 2

private def natToLabel : ℕ → SCSLabel
  | 0 => .A
  | 1 => .B
  | _ => .S

private def threeValuedVars (G : Cslib.Complexity.Graph) (s : List (ℕ × ℕ)) : List ℕ :=
  G.distinctVertices.filter fun w ↦
    (s.any fun q ↦ decide (q.1 = w) && decide (q.2 = 0)) &&
    (s.any fun q ↦ decide (q.1 = w) && decide (q.2 = 1)) &&
    (s.any fun q ↦ decide (q.1 = w) && decide (q.2 = 2))

private def assignThreeMask (s : List (ℕ × ℕ)) (tvs : List ℕ) (mask : ℕ) : List (ℕ × ℕ) :=
  s.filter fun wc ↦
    !(tvs.any fun w ↦ decide (w = wc.1)) || decide (wc.2 = maskLabel mask (tvs.idxOf wc.1))

private def decideHalfMinusKWithMask (qm : (Cslib.Complexity.Graph × ℕ) × ℕ) : Bool :=
  let G := qm.1.1
  let k := qm.1.2
  let mask := qm.2
  hasHalfMinusKBool qm.1 &&
    decide (2 ≤ G.distinctVertices.length) &&
    (isDisconnectedNontrivial G ||
      let V := G.distinctVertices
      V.any fun u ↦ V.any fun v ↦
        decide (u ≠ v) && !(G.adjBool u v) &&
          (V.any fun z ↦ G.adjBool u z && G.adjBool v z) &&
          let s := saturateList G (seedABList G u v)
          let tvs := threeValuedVars G s
          (V.all fun w ↦ s.any fun q ↦ decide (q.1 = w)) &&
            decide (tvs.length ≤ 4 * k) &&
            Cslib.Complexity.TwoSAT.solve (annListToTwoCNF G (assignThreeMask s tvs mask)))

private theorem computableInPolyTime_decideHalfMinusKWithMask :
    ComputableInPolyTime decideHalfMinusKWithMask (encPair encGraphParam encNat) encBool := by
  have hG0 : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.1)
      (encPair encGraphParam encNat) Cslib.Complexity.encGraph := by
    unfold encGraphParam; fun_prop
  have hV0 : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ q.1.1.distinctVertices)
      (encPair encGraphParam encNat) (encList encNat) :=
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hG0
  have htvs : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) ↦ threeValuedVars p.1 p.2)
      (encPair Cslib.Complexity.encGraph encAnnList) (encList encNat) := by
    unfold threeValuedVars
    refine ComputableInPolyTime.filterWithInput
      (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp
        (ComputableInPolyTime.fst Cslib.Complexity.encGraph encAnnList)) ?_
    have hs_t : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × ℕ ↦ q.1.2)
        (encPair (encPair Cslib.Complexity.encGraph encAnnList) encNat) encAnnList := by fun_prop
    have hc_t : ∀ c : ℕ, ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × List (ℕ × ℕ)) × ℕ ↦
          q.1.2.any fun r ↦ decide (r.1 = q.2) && decide (r.2 = c))
        (encPair (encPair Cslib.Complexity.encGraph encAnnList) encNat) encBool :=
      fun _ ↦ ComputableInPolyTime.anyWithInput hs_t (by fun_prop)
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (hc_t 0) (hc_t 1)) (hc_t 2)
  have hassign : ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × List ℕ) × ℕ ↦ assignThreeMask p.1.1 p.1.2 p.2)
      (encPair (encPair encAnnList (encList encNat)) encNat) encAnnList := by
    unfold assignThreeMask
    have hs_proj : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × List ℕ) × ℕ ↦ p.1.1)
        (encPair (encPair encAnnList (encList encNat)) encNat) encAnnList := by fun_prop
    refine ComputableInPolyTime.filterWithInput hs_proj ?_
    have htvs_proj : ComputableInPolyTime
        (fun q : ((List (ℕ × ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) ↦ q.1.1.2)
        (encPair (encPair (encPair encAnnList (encList encNat)) encNat) (encPair encNat encUnary))
        (encList encNat) := by fun_prop
    have hw_proj : ComputableInPolyTime
        (fun q : ((List (ℕ × ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) ↦ q.2.1)
        (encPair (encPair (encPair encAnnList (encList encNat)) encNat) (encPair encNat encUnary))
        encNat := by fun_prop
    have hmask_proj : ComputableInPolyTime
        (fun q : ((List (ℕ × ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) ↦ q.1.2)
        (encPair (encPair (encPair encAnnList (encList encNat)) encNat) (encPair encNat encUnary))
        encNat := by fun_prop
    have hidx : ComputableInPolyTime
        (fun q : ((List (ℕ × ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) ↦ q.1.1.2.idxOf q.2.1)
        (encPair (encPair (encPair encAnnList (encList encNat)) encNat) (encPair encNat encUnary))
        encUnary :=
      ComputableInPolyTime.idxOfWithInput htvs_proj hw_proj
    have hbit0 : ComputableInPolyTime
        (fun q : ((List (ℕ × ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) ↦
          q.1.2.testBit (2 * q.1.1.2.idxOf q.2.1))
        (encPair (encPair (encPair encAnnList (encList encNat)) encNat) (encPair encNat encUnary))
        encBool :=
      ComputableInPolyTime.binary_testBit hmask_proj (by fun_prop)
    have hbit1 : ComputableInPolyTime
        (fun q : ((List (ℕ × ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) ↦
          q.1.2.testBit (2 * q.1.1.2.idxOf q.2.1 + 1))
        (encPair (encPair (encPair encAnnList (encList encNat)) encNat) (encPair encNat encUnary))
        encBool :=
      ComputableInPolyTime.binary_testBit hmask_proj (by fun_prop)
    have hml : ComputableInPolyTime
        (fun q : ((List (ℕ × ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) ↦
          maskLabel q.1.2 (q.1.1.2.idxOf q.2.1))
        (encPair (encPair (encPair encAnnList (encList encNat)) encNat) (encPair encNat encUnary))
        encUnary := by
      have heq_ml : (fun q : ((List (ℕ × ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) ↦
          maskLabel q.1.2 (q.1.1.2.idxOf q.2.1)) =
          fun q ↦ if q.1.2.testBit (2 * q.1.1.2.idxOf q.2.1) then 0
            else if q.1.2.testBit (2 * q.1.1.2.idxOf q.2.1 + 1) then 1 else 2 := rfl
      rw [heq_ml]
      exact hbit0.ite (.const 0) (hbit1.ite (.const 1) (.const 2))
    have hany_tvs : ComputableInPolyTime
        (fun q : ((List (ℕ × ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) ↦
          q.1.1.2.any fun w ↦ decide (w = q.2.1))
        (encPair (encPair (encPair encAnnList (encList encNat)) encNat) (encPair encNat encUnary))
        encBool :=
      ComputableInPolyTime.anyWithInput htvs_proj (by fun_prop)
    exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp' hany_tvs) (by fun_prop)
  have hG2 : ComputableInPolyTime
      (fun x : (((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ ↦ x.1.1.1.1)
      (encPair (encPair (encPair encGraphParam encNat) encNat) encNat)
      Cslib.Complexity.encGraph := by
    unfold encGraphParam; fun_prop
  have hu2 : ComputableInPolyTime
      (fun x : (((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ ↦ x.1.2)
      (encPair (encPair (encPair encGraphParam encNat) encNat) encNat) encNat := by fun_prop
  have hv2 : ComputableInPolyTime
      (fun x : (((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ ↦ x.2)
      (encPair (encPair (encPair encGraphParam encNat) encNat) encNat) encNat := by fun_prop
  have hk2 : ComputableInPolyTime
      (fun x : (((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ ↦ x.1.1.1.2)
      (encPair (encPair (encPair encGraphParam encNat) encNat) encNat) encNat := by
    unfold encGraphParam; fun_prop
  have hm2 : ComputableInPolyTime
      (fun x : (((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ ↦ x.1.1.2)
      (encPair (encPair (encPair encGraphParam encNat) encNat) encNat) encNat := by fun_prop
  have hV2 : ComputableInPolyTime
      (fun x : (((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ ↦ x.1.1.1.1.distinctVertices)
      (encPair (encPair (encPair encGraphParam encNat) encNat) encNat)
      (encList encNat) :=
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hG2
  have hs2 := computableInPolyTime_saturateSeed.comp' ((hG2.prod hu2).prod hv2)
  have htvs2 := htvs.comp' (hG2.prod hs2)
  have htvs_len_bin : ComputableInPolyTime
      (fun x : (((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ ↦
        (threeValuedVars x.1.1.1.1
          (saturateList x.1.1.1.1 (seedABList x.1.1.1.1 x.1.2 x.2))).length)
      (encPair (encPair (encPair encGraphParam encNat) encNat) encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp'
      ((ComputableInPolyTime.length_list encNat).comp' htvs2)
  have hnonempty2 : ComputableInPolyTime
      (fun x : (((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ ↦
        x.1.1.1.1.distinctVertices.all fun w ↦
          (saturateList x.1.1.1.1 (seedABList x.1.1.1.1 x.1.2 x.2)).any fun q ↦ decide (q.1 = w))
      (encPair (encPair (encPair encGraphParam encNat) encNat) encNat) encBool := by
    refine ComputableInPolyTime.allWithInput hV2 ?_
    refine ComputableInPolyTime.anyWithInput
      (hs2.comp (ComputableInPolyTime.fst
        (encPair (encPair (encPair encGraphParam encNat) encNat) encNat) encNat)) ?_
    fun_prop
  have htwo2 :=
    Cslib.Complexity.TwoSAT.computableInPolyTime_solve.comp'
      (computableInPolyTime_annListToTwoCNF.comp'
        (hG2.prod (hassign.comp' ((hs2.prod htvs2).prod hm2))))
  have hcommon2 : ComputableInPolyTime
      (fun x : (((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ ↦
        x.1.1.1.1.distinctVertices.any fun z ↦
          x.1.1.1.1.adjBool x.1.2 z && x.1.1.1.1.adjBool x.2 z)
      (encPair (encPair (encPair encGraphParam encNat) encNat) encNat) encBool := by
    refine ComputableInPolyTime.anyWithInput hV2 ?_
    unfold encGraphParam; fun_prop
  have hle_tvs : ComputableInPolyTime
      (fun x : (((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ ↦
        decide ((threeValuedVars x.1.1.1.1
          (saturateList x.1.1.1.1 (seedABList x.1.1.1.1 x.1.2 x.2))).length ≤ 4 * x.1.1.1.2))
      (encPair (encPair (encPair encGraphParam encNat) encNat) encNat) encBool :=
    ComputableInPolyTime.binary_le' htvs_len_bin
      (ComputableInPolyTime.binary_mul' (.const 4) hk2)
  have hadj_uv : ComputableInPolyTime
      (fun x : (((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ ↦
        !(x.1.1.1.1.adjBool x.1.2 x.2))
      (encPair (encPair (encPair encGraphParam encNat) encNat) encNat) encBool := by
    unfold encGraphParam; fun_prop
  have hne_uv : ComputableInPolyTime
      (fun x : (((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ ↦ decide (x.1.2 ≠ x.2))
      (encPair (encPair (encPair encGraphParam encNat) encNat) encNat) encBool := by fun_prop
  have hbody2 : ComputableInPolyTime
      (fun x : (((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ ↦
        decide (x.1.2 ≠ x.2) && !(x.1.1.1.1.adjBool x.1.2 x.2) &&
          (x.1.1.1.1.distinctVertices.any fun z ↦
            x.1.1.1.1.adjBool x.1.2 z && x.1.1.1.1.adjBool x.2 z) &&
          let s := saturateList x.1.1.1.1 (seedABList x.1.1.1.1 x.1.2 x.2)
          let tvs := threeValuedVars x.1.1.1.1 s
          (x.1.1.1.1.distinctVertices.all fun w ↦ s.any fun q ↦ decide (q.1 = w)) &&
            decide (tvs.length ≤ 4 * x.1.1.1.2) &&
            Cslib.Complexity.TwoSAT.solve
              (annListToTwoCNF x.1.1.1.1 (assignThreeMask s tvs x.1.1.2)))
      (encPair (encPair (encPair encGraphParam encNat) encNat) encNat) encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hne_uv hadj_uv)
        hcommon2)
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hnonempty2 hle_tvs)
        htwo2)
  have hany_uv : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦
        q.1.1.distinctVertices.any fun u ↦ q.1.1.distinctVertices.any fun v ↦
          decide (u ≠ v) && !(q.1.1.adjBool u v) &&
            (q.1.1.distinctVertices.any fun z ↦ q.1.1.adjBool u z && q.1.1.adjBool v z) &&
            let s := saturateList q.1.1 (seedABList q.1.1 u v)
            let tvs := threeValuedVars q.1.1 s
            (q.1.1.distinctVertices.all fun w ↦ s.any fun r ↦ decide (r.1 = w)) &&
              decide (tvs.length ≤ 4 * q.1.2) &&
              Cslib.Complexity.TwoSAT.solve (annListToTwoCNF q.1.1 (assignThreeMask s tvs q.2)))
      (encPair encGraphParam encNat) encBool :=
    ComputableInPolyTime.anyWithInput hV0
      (ComputableInPolyTime.anyWithInput (hV0.comp (ComputableInPolyTime.fst _ _)) hbody2)
  have hlen0 : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ decide (2 ≤ q.1.1.distinctVertices.length))
      (encPair encGraphParam encNat) encBool := by
    have := (ComputableInPolyTime.length_list encNat).comp hV0
    fun_prop
  have hdisc0 : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ isDisconnectedNontrivial q.1.1)
      (encPair encGraphParam encNat) encBool :=
    computableInPolyTime_isDisconnectedNontrivial.comp hG0
  have hdeg0 : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ hasHalfMinusKBool q.1)
      (encPair encGraphParam encNat) encBool :=
    computableInPolyTime_hasHalfMinusKBool.comp (ComputableInPolyTime.fst _ _)
  unfold decideHalfMinusKWithMask
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' hdeg0 hlen0)
    (ComputableInPolyTime.bool_or' hdisc0 hany_uv)

private theorem exists_mask_for_labels (m : ℕ) (f : ℕ → SCSLabel) :
    ∃ mask < 2 ^ (2 * m), ∀ j < m, maskLabel mask j = labelToNat (f j) := by
  induction m generalizing f with
  | zero => exact ⟨0, by simp, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
  | succ m ih =>
    obtain ⟨mask', hlt', hspec'⟩ :=
      ih (fun j ↦ f (j + 1))
    let d : ℕ := match f 0 with | .A => 1 | .B => 2 | .S => 0
    let mask : ℕ := 4 * mask' + d
    have hd_lt : d < 4 := by dsimp only [d]; cases f 0 <;> decide
    refine ⟨mask, ?_, fun j hj ↦ ?_⟩
    · rw [Nat.mul_succ, pow_add]
      change 4 * mask' + d < 2 ^ (2 * m) * 4
      omega
    · cases j with
      | zero =>
        dsimp only [maskLabel, mask, d]
        have hb0 : (4 * mask' + match f 0 with | .A => 1 | .B => 2 | .S => 0).testBit 0 =
            decide (f 0 = .A) := by
          rw [Nat.testBit_zero]; cases f 0 <;> (simp; omega)
        have hb1 : (4 * mask' + match f 0 with | .A => 1 | .B => 2 | .S => 0).testBit 1 =
            decide (f 0 = .B) := by
          rw [Nat.testBit_succ]
          have hdiv : (4 * mask' + match f 0 with | .A => 1 | .B => 2 | .S => 0) / 2 =
              2 * mask' + match f 0 with | .A => 0 | .B => 1 | .S => 0 := by
            cases f 0 <;> dsimp only <;> omega
          rw [hdiv, Nat.testBit_zero]; cases f 0 <;> simp
        simp only [Nat.mul_zero, zero_add, hb0, hb1]
        cases f 0 <;> simp
      | succ j =>
        have hshift0 : mask.testBit (2 * (j + 1)) = mask'.testBit (2 * j) := by
          rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, Nat.testBit_succ, Nat.testBit_succ]
          have hdiv2 : mask / 2 / 2 = mask' := by dsimp only [mask]; omega
          rw [hdiv2]
        have hshift1 : mask.testBit (2 * (j + 1) + 1) = mask'.testBit (2 * j + 1) := by
          rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by omega, Nat.testBit_succ, Nat.testBit_succ]
          have hdiv2 : mask / 2 / 2 = mask' := by dsimp only [mask]; omega
          rw [hdiv2]
        dsimp only [maskLabel]
        rw [hshift0, hshift1]
        exact hspec' j (by omega)

/-- **Theorem 23 (FPT and Kernelization on Multi-Tape Turing Machines)**
(`scsminimumdegreecn.tex:142-144`): `StableCutsetHalfMinusK` is fixed-parameter tractable
(`∈ Cslib.Complexity.FPT encGraphParam Prod.snd`) and admits a polynomial-time kernelization
(`Cslib.Complexity.HasKernel encGraphParam Prod.snd StableCutsetHalfMinusK`). -/
theorem StableCutsetHalfMinusK_mem_FPT_and_hasKernel :
    StableCutsetHalfMinusK ∈ Cslib.Complexity.FPT encGraphParam Prod.snd ∧
      Cslib.Complexity.HasKernel encGraphParam Prod.snd StableCutsetHalfMinusK := by
  let ν (gk : Cslib.Complexity.Graph × ℕ) : ℕ :=
    min (2 * gk.1.distinctVertices.length) (8 * gk.2)
  have hν_poly : ComputableInPolyTime ν encGraphParam encUnary := by
    have hV : ComputableInPolyTime (fun gk : Cslib.Complexity.Graph × ℕ ↦ gk.1.distinctVertices)
        encGraphParam (encList encNat) :=
      Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp
        (ComputableInPolyTime.fst Cslib.Complexity.encGraph encNat)
    have hleft : ComputableInPolyTime
        (fun gk : Cslib.Complexity.Graph × ℕ ↦ 2 * gk.1.distinctVertices.length)
        encGraphParam encUnary := by
      have := (ComputableInPolyTime.length_list encNat).comp hV
      fun_prop
    have hright : ComputableInPolyTime (fun gk : Cslib.Complexity.Graph × ℕ ↦ 8 * gk.2)
        encGraphParam encNat := by
      unfold encGraphParam; fun_prop
    exact ComputableInPolyTime.binary_min_unary' hleft hright
  have hfA : ∀ gk : Cslib.Complexity.Graph × ℕ,
      gk ∈ StableCutsetHalfMinusK ↔
        ∃ mask < 2 ^ ν gk, decideHalfMinusKWithMask (gk, mask) ∈ ({b : Bool | b = true}) := by
    intro ⟨G, k⟩
    simp only [StableCutsetHalfMinusK, Set.mem_ofPred_eq]
    have hpos_pow : 0 < 2 ^ ν (G, k) := Nat.two_pow_pos _
    by_cases hdeg_ok : Graph.numVertices G ≤ 2 * (Graph.minDeg G + k)
    · have hdegB : hasHalfMinusKBool (G, k) = true :=
        (hasHalfMinusKBool_eq_true_iff (G, k)).mpr hdeg_ok
      by_cases h2 : 2 ≤ G.distinctVertices.length
      · by_cases hconn : G.induced.Connected
        · have hdiscF : isDisconnectedNontrivial G = false :=
            Bool.eq_false_iff.mpr fun htr ↦
              (isDisconnectedNontrivial_eq_true_iff G h2).mp htr hconn
          simp only [hdeg_ok, true_and, decideHalfMinusKWithMask, hdegB, h2, decide_true,
            hdiscF, Bool.false_or, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_true_eq, List.all_eq_true, G.mem_distinctVertices]
          rw [mem_StableCutset_iff, hasStableCutset_iff_exists_distTwo_seedAB G.induced hconn]
          constructor
          · rintro ⟨u', v', huv', hnadj', ⟨s₀, hs₀⟩, hscs⟩
            have hscs_p : HasAnnotatedSCS G.induced (applyRules G.induced (seedAB u' v')) :=
              (hasAnnotatedSCS_applyRules_iff G.induced (seedAB u' v')).mpr hscs
            obtain ⟨ℓ, hℓ⟩ := hscs_p
            let p := applyRules G.induced (seedAB u' v')
            have hne_p : ∀ w : {x // x ∈ G.vertices}, p w ≠ ∅ := fun w h0 ↦ by
              have hmw : ℓ w ∈ p w := hℓ.mem_possible w
              exact Finset.notMem_empty _ (h0 ▸ hmw)
            have hdeg_real :
                (Fintype.card {w // w ∈ G.vertices} : ℝ) / 2 - (k : ℝ) ≤
                  (G.induced.minDegree : ℝ) := by
              rw [card_induced_eq_numVertices]
              have : (Graph.numVertices G : ℝ) ≤ ((2 * (Graph.minDeg G + k) : ℕ) : ℝ) :=
                Nat.cast_le.mpr hdeg_ok
              push_cast at this; linarith
            have ⟨_, _, hvars_le⟩ := kern_reduced_32CSP_vars_le G.induced hdeg_real huv' hnadj'
              hs₀ hne_p
            rw [BinaryCSP.vars_eliminateLeTwoVars, annotationTo32CSP_vars,
              annotationTo32CSP_domain] at hvars_le
            let s := saturateList G (seedABList G u'.1 v'.1)
            let tvs := threeValuedVars G s
            have hmem_s := mem_saturateList_iff G (u := u') (v := v')
            have htvs_mem : ∀ w : ℕ, w ∈ tvs ↔
                ∃ hw : w ∈ G.vertices, 2 < (p ⟨w, hw⟩).card := by
              intro w
              simp only [tvs, threeValuedVars, List.mem_filter, Bool.and_eq_true, List.any_eq_true,
                decide_eq_true_eq, G.mem_distinctVertices]
              constructor
              · rintro ⟨hwV, ⟨⟨q0, hq0, hq01, hq02⟩, ⟨q1, hq1, hq11, hq12⟩⟩, ⟨q2, hq2, hq21, hq22⟩⟩
                obtain ⟨hw0, c0, hc0, hm0⟩ := (hmem_s q0).mp hq0
                obtain ⟨hw1, c1, hc1, hm1⟩ := (hmem_s q1).mp hq1
                obtain ⟨hw2, c2, hc2, hm2⟩ := (hmem_s q2).mp hq2
                have e0 : c0 = .A := by cases c0 <;> simp_all
                have e1 : c1 = .B := by cases c1 <;> simp_all
                have e2 : c2 = .S := by cases c2 <;> simp_all
                subst e0 e1 e2
                have x0 : (⟨q0.1, hw0⟩ : {x // x ∈ G.vertices}) = ⟨w, hwV⟩ := Subtype.ext hq01
                have x1 : (⟨q1.1, hw1⟩ : {x // x ∈ G.vertices}) = ⟨w, hwV⟩ := Subtype.ext hq11
                have x2 : (⟨q2.1, hw2⟩ : {x // x ∈ G.vertices}) = ⟨w, hwV⟩ := Subtype.ext hq21
                rw [x0] at hm0; rw [x1] at hm1; rw [x2] at hm2
                have hp_eq : p ⟨w, hwV⟩ = {.A, .B, .S} := by
                  ext c; cases c <;> simp [p, hm0, hm1, hm2]
                exact ⟨hwV, by rw [hp_eq]; decide⟩
              · rintro ⟨hwV, hcard3⟩
                have hp_all : ∀ c : SCSLabel, c ∈ p ⟨w, hwV⟩ := by
                  have hcard_eq : (p ⟨w, hwV⟩).card = (Finset.univ : Finset SCSLabel).card :=
                    le_antisymm (Finset.card_le_univ _)
                      (by change 3 ≤ (p ⟨w, hwV⟩).card; omega)
                  have heq := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard_eq.ge
                  intro c; rw [heq]; exact Finset.mem_univ c
                exact ⟨hwV,
                  ⟨⟨(w, 0), (hmem_s _).mpr ⟨hwV, .A, labelToNat_A.symm, hp_all .A⟩, rfl, rfl⟩,
                   ⟨(w, 1), (hmem_s _).mpr ⟨hwV, .B, labelToNat_B.symm, hp_all .B⟩, rfl, rfl⟩⟩,
                  ⟨(w, 2), (hmem_s _).mpr ⟨hwV, .S, labelToNat_S.symm, hp_all .S⟩, rfl, rfl⟩⟩
            have htvs_nodup : tvs.Nodup := G.nodup_distinctVertices.filter _
            have htvs_len_eq : tvs.length =
                (Finset.univ.filter fun w : {x // x ∈ G.vertices} ↦ 2 < (p w).card).card := by
              rw [← List.toFinset_card_of_nodup htvs_nodup]
              have hmap_card : ((Finset.univ.filter fun w : {x // x ∈ G.vertices} ↦
                  2 < (p w).card).map (Function.Embedding.subtype _)).card =
                (Finset.univ.filter fun w : {x // x ∈ G.vertices} ↦ 2 < (p w).card).card :=
                Finset.card_map _
              rw [← hmap_card]; congr 1; ext w
              simp only [List.mem_toFinset, htvs_mem, Finset.mem_map, Finset.mem_filter,
                Finset.mem_univ, true_and, Function.Embedding.coe_subtype]
              exact ⟨fun ⟨hwV, h3⟩ ↦ ⟨⟨w, hwV⟩, h3, rfl⟩,
                fun ⟨⟨w', hw'V⟩, h3, heq⟩ ↦ by subst heq; exact ⟨hw'V, h3⟩⟩
            have hvars_le' :
                (Finset.univ.filter fun w : {x // x ∈ G.vertices} ↦ 2 < (p w).card).card ≤
                  4 * k - 3 := hvars_le
            have htvs_le_4k : tvs.length ≤ 4 * k := by omega
            have htvs_le_n : tvs.length ≤ G.distinctVertices.length :=
              (List.Sublist.length_le List.filter_sublist)
            let f_choice (j : ℕ) : SCSLabel :=
              if hj : j < tvs.length then
                have hwV : tvs[j] ∈ G.vertices := ((htvs_mem tvs[j]).mp (List.getElem_mem hj)).1
                ℓ ⟨tvs[j], hwV⟩
              else .A
            obtain ⟨mask, hmask_lt, hmask_spec⟩ := exists_mask_for_labels tvs.length f_choice
            have h2m_le_ν : 2 * tvs.length ≤ ν (G, k) := by
              dsimp only [ν]; omega
            refine ⟨mask, hmask_lt.trans_le (Nat.pow_le_pow_right (by norm_num) h2m_le_ν),
              u'.1, u'.2, v'.1, v'.2,
              ⟨⟨⟨Subtype.coe_ne_coe.mpr huv', (G.adjBool_eq_false_iff _ _).mpr hnadj'⟩,
                ⟨s₀.1, s₀.2, (G.adjBool_eq_true_iff _ _).mpr
                  ((G.induced.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hs₀).1),
                 (G.adjBool_eq_true_iff _ _).mpr
                  ((G.induced.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hs₀).2)⟩⟩,
                ⟨⟨fun w hwV ↦ ⟨(w, labelToNat (ℓ ⟨w, hwV⟩)),
                  (hmem_s _).mpr ⟨hwV, ℓ ⟨w, hwV⟩, rfl, hℓ.mem_possible ⟨w, hwV⟩⟩, rfl⟩,
                  htvs_le_4k⟩, ?_⟩⟩⟩
            let p_mask : Annotation {w // w ∈ G.vertices} := fun w ↦
              if w.1 ∈ tvs then {natToLabel (maskLabel mask (tvs.idxOf w.1))} else p w
            have hassign_iff : ∀ pair : ℕ × ℕ, pair ∈ assignThreeMask s tvs mask ↔
                ∃ (hw : pair.1 ∈ G.vertices) (c : SCSLabel),
                  pair.2 = labelToNat c ∧ c ∈ p_mask ⟨pair.1, hw⟩ := by
              intro ⟨w, t⟩
              simp only [assignThreeMask, List.mem_filter, Bool.or_eq_true, Bool.not_eq_true',
                List.any_eq_false, decide_eq_true_eq]
              constructor
              · rintro ⟨hs_in, hnot_in | ht_eq⟩
                · obtain ⟨hwV, c, hc, hcp⟩ := (hmem_s (w, t)).mp hs_in
                  have hwn : w ∉ tvs := fun hm ↦ hnot_in w hm rfl
                  exact ⟨hwV, c, hc, by simp [p_mask, p, hwn, hcp]⟩
                · obtain ⟨hwV, _, _, _⟩ := (hmem_s (w, t)).mp hs_in
                  by_cases hwm : w ∈ tvs
                  · let c := natToLabel (maskLabel mask (tvs.idxOf w))
                    have htag : labelToNat c = maskLabel mask (tvs.idxOf w) := by
                      dsimp only [c, maskLabel, natToLabel]
                      split_ifs <;> simp
                    exact ⟨hwV, c, ht_eq.trans htag.symm, by simp [p_mask, hwm, c]⟩
                  · obtain ⟨_, c, hc, hcp⟩ := (hmem_s (w, t)).mp hs_in
                    exact ⟨hwV, c, hc, by simp [p_mask, p, hwm, hcp]⟩
              · rintro ⟨hwV, c, rfl, hcm⟩
                by_cases hwm : w ∈ tvs
                · simp only [p_mask, hwm, ↓reduceIte, Finset.mem_singleton] at hcm
                  subst hcm
                  have h3 := ((htvs_mem w).mp hwm).2
                  have hp_all : ∀ d : SCSLabel, d ∈ p ⟨w, hwV⟩ := by
                    have hcard_eq : (p ⟨w, hwV⟩).card = (Finset.univ : Finset SCSLabel).card :=
                      le_antisymm (Finset.card_le_univ _) (by
                        have : 2 < (p ⟨w, hwV⟩).card := h3
                        change 3 ≤ (p ⟨w, hwV⟩).card; omega)
                    have heq := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard_eq.ge
                    intro d; rw [heq]; exact Finset.mem_univ d
                  have htag : labelToNat (natToLabel (maskLabel mask (tvs.idxOf w))) =
                      maskLabel mask (tvs.idxOf w) := by
                    dsimp only [maskLabel, natToLabel]; split_ifs <;> simp
                  exact ⟨(hmem_s _).mpr ⟨hwV, _, rfl, hp_all _⟩, Or.inr htag⟩
                · simp only [p_mask, hwm, ↓reduceIte] at hcm
                  refine ⟨(hmem_s _).mpr ⟨hwV, c, rfl, hcm⟩, Or.inl ?_⟩
                  intro w' hw' heq; exact hwm (heq ▸ hw')
            rw [solve_annListToTwoCNF_iff G p_mask _ hassign_iff]
            refine ⟨fun w ↦ ?_, ℓ, (satisfies_annotationTo32CSP_iff _ _ ℓ).mpr ⟨fun w ↦ ?_,
              hℓ.adj_compatible⟩⟩
            · dsimp only [p_mask]; split_ifs with hwm
              · simp
              · by_contra hgt; push Not at hgt
                exact hwm ((htvs_mem w.1).mpr ⟨w.2, hgt⟩)
            · dsimp only [p_mask]; split_ifs with hwm
              · let j := tvs.idxOf w.1
                have hj : j < tvs.length := List.idxOf_lt_length_iff.mpr hwm
                have hget : tvs[j] = w.1 := List.getElem_idxOf hj
                have hspec_j := hmask_spec j hj
                have hf_eq : f_choice j = ℓ w := by
                  dsimp only [f_choice]; rw [dite_eq_left hj]
                  congr 1; exact Subtype.ext hget
                rw [hf_eq] at hspec_j
                have hnat_inv : ∀ d : SCSLabel, natToLabel (labelToNat d) = d := by
                  intro d; cases d <;> simp [natToLabel]
                simp [j, hspec_j, hnat_inv]
              · exact hℓ.mem_possible w
          · rintro ⟨mask, _, u, huV, v, hvV,
              ⟨⟨⟨huv, hadjB⟩, ⟨z, hzV, huzB, hvzB⟩⟩, ⟨_, _⟩, htwo⟩⟩
            let u' : {w // w ∈ G.vertices} := ⟨u, huV⟩
            let v' : {w // w ∈ G.vertices} := ⟨v, hvV⟩
            let z' : {w // w ∈ G.vertices} := ⟨z, hzV⟩
            have huv' : u' ≠ v' := fun h ↦ huv (congrArg Subtype.val h)
            have hnadj' : ¬ G.induced.Adj u' v' := (G.adjBool_eq_false_iff u v).mp hadjB
            have hzC : z' ∈ commonNeigh G.induced u' v' := Finset.mem_inter.mpr
              ⟨(G.induced.mem_neighborFinset _ _).mpr ((G.adjBool_eq_true_iff u z).mp huzB),
               (G.induced.mem_neighborFinset _ _).mpr ((G.adjBool_eq_true_iff v z).mp hvzB)⟩
            let p := applyRules G.induced (seedAB u' v')
            let s := saturateList G (seedABList G u v)
            let tvs := threeValuedVars G s
            have hmem_s := mem_saturateList_iff G (u := u') (v := v')
            -- Every pair in assignThreeMask s tvs mask is in s!
            -- Even simpler: let p_sub(w) := {c ∈ p w | (w.1, labelToNat c) ∈ assignThreeMask s tvs
            -- mask}:
            let p_sub : Annotation {w // w ∈ G.vertices} := fun w ↦
              (p w).filter fun c ↦ (w.1, labelToNat c) ∈ assignThreeMask s tvs mask
            have hsub_iff : ∀ pair : ℕ × ℕ, pair ∈ assignThreeMask s tvs mask ↔
                ∃ (hw : pair.1 ∈ G.vertices) (c : SCSLabel),
                  pair.2 = labelToNat c ∧ c ∈ p_sub ⟨pair.1, hw⟩ := by
              intro ⟨w, t⟩
              constructor
              · intro hm
                have hms : (w, t) ∈ s := (List.mem_filter.mp hm).1
                obtain ⟨hwV, c, hc, hcp⟩ := (hmem_s (w, t)).mp hms
                exact ⟨hwV, c, hc, Finset.mem_filter.mpr ⟨hcp, hc ▸ hm⟩⟩
              · rintro ⟨hwV, c, rfl, hcm⟩
                exact (Finset.mem_filter.mp hcm).2
            obtain ⟨_, ℓ, hsat_sub⟩ := (solve_annListToTwoCNF_iff G p_sub _ hsub_iff).mp htwo
            obtain ⟨hm_sub, hc_sub⟩ := (satisfies_annotationTo32CSP_iff _ _ ℓ).mp hsat_sub
            have hm_seed : ∀ w : {x // x ∈ G.vertices}, ℓ w ∈ seedAB u' v' w := fun w ↦
              applyRules_subset G.induced (seedAB u' v') w (Finset.mem_of_mem_filter _ (hm_sub w))
            have hlu : ℓ u' = .A := by
              have h1 := hm_seed u'; rwa [seedAB_left huv', Finset.mem_singleton] at h1
            have hlv : ℓ v' = .B := by simpa using hm_seed v'
            exact ⟨u', v', huv', hnadj', ⟨z', hzC⟩, ℓ, hm_seed, hc_sub, ⟨u', hlu⟩, ⟨v', hlv⟩,
              exists_S_of_connected_of_compatible hconn hc_sub ⟨u', hlu⟩ ⟨v', hlv⟩⟩
        · have hdiscT : isDisconnectedNontrivial G = true :=
            (isDisconnectedNontrivial_eq_true_iff G h2).mpr hconn
          have hscs : G ∈ StableCutset := hasStableCutset_of_disconnected_nontrivial G h2 hconn
          simp only [hdeg_ok, hscs, and_self, true_iff, decideHalfMinusKWithMask, hdegB, h2,
            decide_true, hdiscT, Bool.true_or, Bool.and_self]
          exact ⟨0, hpos_pow, trivial⟩
      · have hsub : Subsingleton {w // w ∈ G.vertices} := by
          refine ⟨fun a b ↦ Subtype.ext ?_⟩
          have ha := G.mem_distinctVertices.mpr a.2
          have hb := G.mem_distinctVertices.mpr b.2
          rcases h : G.distinctVertices with _ | ⟨x, _ | ⟨y, ys⟩⟩
          · simp [h] at ha
          · simp only [h, List.mem_singleton] at ha hb; exact ha.trans hb.symm
          · simp [h] at h2
        have hnscs : G ∉ StableCutset := by
          rw [mem_StableCutset_iff]
          exact @PaperLib.SimpleGraph.not_hasStableCutset_of_subsingleton _ _ hsub
        simp [hnscs, decideHalfMinusKWithMask, h2]
    · have hdegF : hasHalfMinusKBool (G, k) = false :=
        Bool.eq_false_iff.mpr fun htr ↦ hdeg_ok ((hasHalfMinusKBool_eq_true_iff (G, k)).mp htr)
      simp [hdeg_ok, decideHalfMinusKWithMask, hdegF]
  have hB : Cslib.Complexity.DecidableInExpTime ({b : Bool | b = true}) encBool (fun _ ↦ 0) 0 :=
    Cslib.Complexity.DecidableInExpTime.of_computableInPolyTime .id' (fun _ ↦ Iff.rfl)
  have hexp : Cslib.Complexity.DecidableInExpTime StableCutsetHalfMinusK encGraphParam
      (fun gk ↦ 8 * gk.2) ((1 : ℝ) / (1 : ℕ) + (0 : ℕ) * (0 : ℝ)) :=
    Cslib.Complexity.DecidableInExpTime.of_exhaustiveSearch
      computableInPolyTime_decideHalfMinusKWithMask
      hν_poly hfA (c := 0) (fun _ _ ↦ by simp) (M := 1) (K := 0)
      (fun gk ↦ by dsimp only [ν]; omega) le_rfl hB
  have hfpt8 : StableCutsetHalfMinusK ∈ Cslib.Complexity.FPT encGraphParam (fun gk ↦ 8 * gk.2) :=
    hexp.mem_FPT
  have hfpt : StableCutsetHalfMinusK ∈ Cslib.Complexity.FPT encGraphParam Prod.snd :=
    Cslib.Complexity.FPT_subset_FPT_of_le_comp (h := fun k ↦ 8 * k) (fun _ ↦ le_rfl) hfpt8
  have _ : Nonempty (Cslib.Complexity.Graph × ℕ) := ⟨({ vertices := [], edges := [] }, 0)⟩
  exact ⟨hfpt, Cslib.Complexity.hasKernel_of_mem_FPT hfpt⟩

end Papers.arxiv_2510_09432
