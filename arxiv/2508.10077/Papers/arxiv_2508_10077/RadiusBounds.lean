module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Sonwabile Mafunda,
   Sufiyan Mallu, "Proximity and radius in outerplanar graphs with bounded faces",
   arXiv:2508.10077, https://arxiv.org/abs/2508.10077, DOI:
   https://doi.org/10.1016/j.disc.2026.115250. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10077.Defs
public import Papers.arxiv_2508_10077.ClassicalBounds
public import Papers.arxiv_2508_10077.OuterplanarCycles
public import Papers.arxiv_2508_10077.WeakDual
public import PaperLib.Combinatorics.SimpleGraph.ChordalMetric
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Radius Bounds for Maximal and Bounded-Face Outerplanar Graphs

Formalizes Section 4 of `arXiv:2508.10077` ("Proximity and radius in outerplanar graphs with
bounded faces" by Peter Dankelmann, Sonwabile Mafunda, and Sufiyan Mallu), proved under
standard Lean axioms.

## Main declarations

- **Chordal radius–diameter relation (Chang–Nemhauser)**:
  `two_mul_radius_sub_two_le_diam_of_isChordal`.
- **Diameter bound for 2-connected graphs and maximal outerplanar radius bound**:
  `diam_le_half_card_of_isVertexConnected_two`,
  `toNat_radius_le_quarter_add_one_of_isMaximalOuterplanar`.
- **Radius bound for 2-connected outerplanar graphs with bounded interior faces**:
  `toNat_radius_le_quarter_add_one_of_face_le`.
- **Sharpness ladder family**:
  `ladderRadiusGraph`, `ladderRadiusGraph_def`, `ladderRadiusGraph_adj`,
  `hasNoncrossingEdges_ladderRadiusGraph`, `isOuterplanar_ladderRadiusGraph`,
  `isVertexConnected_ladderRadiusGraph`, `interiorFace_card_le_four_ladderRadiusGraph`,
  `toNat_radius_ladderRadiusGraph`.
- **Interior-face lower bound on radius**:
  `half_face_div_two_le_radius`, `half_face_sub_one_le_radius`.
-/

public section

namespace Papers.arxiv_2508_10077

open SimpleGraph

/-! ### Chordal Radius–Diameter Relation and Maximal Outerplanar Radius Bound -/

section ChordalAndMaximalOuterplanar

/-- **Chang–Nemhauser radius–diameter relation**: for every finite connected chordal graph `G`,
`2 * G.radius.toNat - 2 ≤ G.diam ≤ 2 * G.radius.toNat`. -/
theorem two_mul_radius_sub_two_le_diam_of_isChordal {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hch : G.IsChordal) :
    2 * G.radius.toNat - 2 ≤ G.diam ∧ G.diam ≤ 2 * G.radius.toNat := by
  refine ⟨IsChordal.two_mul_radius_toNat_sub_two_le_diam hch hconn, ?_⟩
  have hle : G.ediam ≤ 2 * G.radius := G.ediam_le_two_mul_radius
  have hdiam : (G.diam : ℕ∞) = G.ediam := ENat.natCast_toNat hconn.ediam_ne_top
  rw [← hdiam, ← hconn.coe_toNat_radius] at hle
  have hle' : (G.diam : ℕ∞) ≤ ((2 * G.radius.toNat : ℕ) : ℕ∞) := by
    simpa [Nat.cast_mul] using hle
  exact Nat.cast_le.mp hle'

/-- Every finite `2`-vertex-connected graph `G` has diameter at most `Fintype.card V / 2`. -/
theorem diam_le_half_card_of_isVertexConnected_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h2 : G.IsVertexConnected 2) :
    G.diam ≤ Fintype.card V / 2 := by
  classical
  have hconn : G.Connected := h2.connected (by decide)
  have hcard3 : 3 ≤ Fintype.card V := by
    have := h2.add_one_le_natCard
    rwa [Nat.card_eq_fintype_card] at this
  have hlt : 2 < Nat.card V := by
    rw [Nat.card_eq_fintype_card]
    omega
  have hdist_le : ∀ u v : V, G.dist u v ≤ Fintype.card V / 2 := by
    intro u v
    rcases eq_or_ne u v with rfl | huv
    · simp
    · obtain ⟨P, _, hP_path, hP_disj⟩ :=
        (isVertexConnected_iff_forall_exists_paths hlt).mp h2 u v huv
      let S : Fin 2 → Finset V := fun i ↦ (P i).support.toFinset \ {u, v}
      have hS_card : ∀ i : Fin 2, (S i).card + 1 = (P i).length := by
        intro i
        have hsub : ({u, v} : Finset V) ⊆ (P i).support.toFinset := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [List.mem_toFinset]
          rcases hx with rfl | rfl
          · exact Walk.start_mem_support (P i)
          · exact Walk.end_mem_support (P i)
        have hcard_supp : (P i).support.toFinset.card = (P i).length + 1 := by
          rw [List.toFinset_card_of_nodup (hP_path i).support_nodup, Walk.length_support]
        have hcard_pair : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
        have hpos : 1 ≤ (P i).length := by
          cases hpi : P i with
          | nil => exact (huv rfl).elim
          | cons _ _ => simp
        have hsdiff : (S i).card = (P i).support.toFinset.card - ({u, v} : Finset V).card :=
          Finset.card_sdiff_of_subset hsub
        omega
      have hdisj : Disjoint (S 0) (S 1) := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        simp only [S, Finset.mem_sdiff, List.mem_toFinset, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hx0 hx1
        have hid := Walk.internallyDisjoint_def.mp (hP_disj (by decide : (0 : Fin 2) ≠ 1))
          x hx0.1 hx1.1
        exact hid.elim hx0.2.1 hx0.2.2
      have hsub_univ : S 0 ∪ S 1 ⊆ Finset.univ \ {u, v} := by
        intro x hx
        simp only [S, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
        exact hx.elim (fun h ↦ h.2) (fun h ↦ h.2)
      have hcard_compl : (Finset.univ \ ({u, v} : Finset V)).card = Fintype.card V - 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_pair huv]
      have hsum_S : (S 0).card + (S 1).card ≤ Fintype.card V - 2 := by
        rw [← Finset.card_union_of_disjoint hdisj, ← hcard_compl]
        exact Finset.card_le_card hsub_univ
      have h0 := hS_card 0
      have h1 := hS_card 1
      have hd0 : G.dist u v ≤ (P 0).length := G.dist_le (P 0)
      have hd1 : G.dist u v ≤ (P 1).length := G.dist_le (P 1)
      omega
  have hediam : G.ediam ≤ ((Fintype.card V / 2 : ℕ) : ℕ∞) := by
    rw [SimpleGraph.ediam]
    refine iSup₂_le fun u v ↦ ?_
    rw [← ENat.natCast_toNat (hconn.edist_ne_top u v)]
    exact Nat.cast_le.mpr (hdist_le u v)
  have hdiam : (G.diam : ℕ∞) = G.ediam := ENat.natCast_toNat hconn.ediam_ne_top
  rw [← hdiam] at hediam
  exact Nat.cast_le.mp hediam

/-- **Maximal outerplanar radius bound**: every finite nonempty maximal outerplanar graph `G`
satisfies `G.radius.toNat ≤ Fintype.card V / 4 + 1`. -/
theorem toNat_radius_le_quarter_add_one_of_isMaximalOuterplanar {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} (hmax : IsMaximalOuterplanar G) :
    G.radius.toNat ≤ Fintype.card V / 4 + 1 := by
  by_cases hcard3 : 3 ≤ Fintype.card V
  · have h2 : G.IsVertexConnected 2 := hmax.isVertexConnected_two hcard3
    have hconn : G.Connected := h2.connected (by decide)
    have hch : G.IsChordal := hmax.isChordal
    have hcn := (two_mul_radius_sub_two_le_diam_of_isChordal hconn hch).1
    have hdiam := diam_le_half_card_of_isVertexConnected_two h2
    omega
  · have hG_top : G = ⊤ :=
      hmax.eq_of_le (isOuterplanar_of_card_le_three (⊤ : SimpleGraph V) (by omega)) le_top
    subst hG_top
    obtain ⟨u⟩ := ‹Nonempty V›
    have hecc : (⊤ : SimpleGraph V).eccent u ≤ 1 := by
      rw [SimpleGraph.eccent]
      refine iSup_le fun v ↦ ?_
      rcases eq_or_ne u v with rfl | huv
      · simp
      · rw [SimpleGraph.edist_top_of_ne huv]
    have hrad : (⊤ : SimpleGraph V).radius ≤ 1 := (⊤ : SimpleGraph V).radius_le_eccent.trans hecc
    have hrad_nat : (⊤ : SimpleGraph V).radius.toNat ≤ 1 := by
      have hne : (⊤ : SimpleGraph V).radius ≠ ⊤ := ne_top_of_le_ne_top (by simp) hrad
      rw [← ENat.natCast_toNat hne] at hrad
      exact Nat.cast_le.mp hrad
    omega

end ChordalAndMaximalOuterplanar

/-! ### Radius Bound for 2-Connected Outerplanar Graphs with Bounded Faces -/

section BoundedFaceRadius

private lemma cycleDist_fin_add_le {k : ℕ} [NeZero k] (a : Fin k) (d : Fin k) :
    cycleDist k a (a + d) ≤ d.val := by
  rw [cycleDist_def]
  refine (min_le_left _ _).trans ?_
  have hsub : a + d - a = d := by abel
  rw [hsub]

private lemma cycleDist_fin_sub_le {k : ℕ} [NeZero k] (a : Fin k) (d : Fin k) :
    cycleDist k (a - d) a ≤ d.val := by
  rw [cycleDist_def]
  refine (min_le_left _ _).trans ?_
  have hsub : a - (a - d) = d := by abel
  rw [hsub]

private lemma fin_ofNat_add {k : ℕ} [NeZero k] (a b : ℕ) :
    Fin.ofNat k a + Fin.ofNat k b = Fin.ofNat k (a + b) := by
  ext
  simp [Fin.val_add, Nat.add_mod]

/-- **Bounded-face outerplanar radius bound**: if `G` is a finite `2`-vertex-connected outerplanar
graph such that every interior face has length at most `(Fintype.card V + 2) / 4`, then
`G.radius.toNat ≤ Fintype.card V / 4 + 1`. -/
theorem toNat_radius_le_quarter_add_one_of_face_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hO : G.IsOuterplanar) (h2 : G.IsVertexConnected 2)
    (hf : ∀ F : InteriorFace G, F.1.card ≤ (Fintype.card V + 2) / 4) :
    G.radius.toNat ≤ Fintype.card V / 4 + 1 := by
  classical
  obtain ⟨hn, e, F, hNI, hwrap, hp_bound, hsum_card⟩ :=
    exists_median_face_arc_decomposition hO h2
  let n : ℕ := Fintype.card V
  let H : SimpleGraph (Fin n) := G.comap e.toEmbedding
  let hiso : H ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hNC : H.HasNoncrossingEdges := hNI.hasNoncrossingEdges
  have hconnH : H.Connected :=
    (connected_cycleGraph (by omega : 1 ≤ n)).mono
      (isNoncrossingInterval_cycleGraph_le hn hNI hwrap)
  let k : ℕ := F.1.card
  have hk3 : 3 ≤ k := F.2.1
  have : NeZero k := ⟨by omega⟩
  have hk_le : k ≤ (n + 2) / 4 := by
    have hcard_eq : (InteriorFace.congrEquiv hiso F).1.card = k := by
      simp [k, InteriorFace.congrEquiv_apply]
    simpa [hcard_eq, n] using hf (InteriorFace.congrEquiv hiso F)
  let p : Fin k → ℕ := fun i ↦ (arcFinset F.orderEmb i).card
  have hsum_p : k + ∑ r : Fin k, p r = n := hsum_card
  obtain ⟨i₀, _, hi₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin k)) p Finset.univ_nonempty
  have herase_nonempty : (Finset.univ.erase i₀).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨j, hj_mem, hj_max⟩ :=
    Finset.exists_max_image (Finset.univ.erase i₀) p herase_nonempty
  have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj_mem).1
  let step : Fin k := j - i₀
  have hstep_pos : 1 ≤ step.val := by
    by_contra h0
    have hval0 : step.val = 0 := by omega
    have : j - i₀ = 0 := Fin.ext hval0
    exact hj_ne (sub_eq_zero.mp this)
  have hstep_lt : step.val < k := step.isLt
  let s : ℕ := if step.val ≤ k / 2 then step.val else k - step.val
  have hs_pos : 1 ≤ s := by dsimp only [s]; split_ifs <;> omega
  have hs_le : s ≤ k / 2 := by dsimp only [s]; split_ifs <;> omega
  let dir : ℕ → Fin k := fun t ↦
    if step.val ≤ k / 2 then i₀ + Fin.ofNat k t else i₀ - Fin.ofNat k (t - 1)
  have hdir1_mem :
      F.orderEmb (dir 1) ∈ ({F.orderEmb i₀, F.orderEmb (arcNext i₀)} : Set (Fin n)) := by
    dsimp only [dir]
    split_ifs
    · refine Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr ?_)
      congr 1
      rw [arcNext_eq_add_one (by omega : 1 < k)]
      rfl
    · refine Set.mem_insert_iff.mpr (Or.inl ?_)
      congr 1
      have h0 : Fin.ofNat k (1 - 1) = 0 := by ext; simp
      rw [h0, sub_zero]
  have hdirs_mem :
      F.orderEmb (dir s) ∈ ({F.orderEmb j, F.orderEmb (arcNext j)} : Set (Fin n)) := by
    dsimp only [dir, s]
    split_ifs with hle
    · refine Set.mem_insert_iff.mpr (Or.inl ?_)
      congr 1
      have hst : Fin.ofNat k step.val = step := by ext; simp
      rw [hst]
      dsimp only [step]
      abel
    · refine Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr ?_)
      congr 1
      rw [arcNext_eq_add_one (by omega : 1 < k)]
      have hsum : (j + 1) + Fin.ofNat k (k - step.val - 1) = i₀ := by
        have hstep_eq : j = i₀ + step := by dsimp only [step]; abel
        rw [hstep_eq, add_assoc, add_assoc]
        suffices h0 : step + (1 + Fin.ofNat k (k - step.val - 1)) = 0 by
          rw [h0, add_zero]
        ext
        simp only [Fin.val_add, Fin.val_one' k, Fin.val_ofNat, Fin.val_zero,
          Nat.mod_eq_of_lt (by omega : 1 < k),
          Nat.mod_eq_of_lt (by omega : k - step.val - 1 < k)]
        rw [Nat.add_mod_mod]
        have hEq : step.val + (1 + (k - step.val - 1)) = k := by omega
        rw [hEq, Nat.mod_self]
      exact (eq_sub_of_add_eq hsum).symm
  have hdist_dir1 : ∀ m, 1 ≤ m → m ≤ s → (cycleGraph k).dist (dir m) (dir 1) ≤ m - 1 := by
    intro m hm1 hms
    rw [dist_cycleGraph, cycleDist_comm]
    dsimp only [dir]
    split_ifs
    · have hEq : i₀ + Fin.ofNat k m = (i₀ + Fin.ofNat k 1) + Fin.ofNat k (m - 1) := by
        rw [add_assoc, fin_ofNat_add]
        have : 1 + (m - 1) = m := by omega
        rw [this]
      rw [hEq]
      refine (cycleDist_fin_add_le _ _).trans ?_
      simp [Nat.mod_eq_of_lt (by omega : m - 1 < k)]
    · rw [cycleDist_comm]
      have h0 : Fin.ofNat k (1 - 1) = 0 := by ext; simp
      rw [h0, sub_zero]
      refine (cycleDist_fin_sub_le _ _).trans ?_
      simp [Nat.mod_eq_of_lt (by omega : m - 1 < k)]
  have hdist_dirs : ∀ m, 1 ≤ m → m ≤ s → (cycleGraph k).dist (dir m) (dir s) ≤ s - m := by
    intro m hm1 hms
    rw [dist_cycleGraph]
    dsimp only [dir]
    split_ifs
    · have hEq : i₀ + Fin.ofNat k s = (i₀ + Fin.ofNat k m) + Fin.ofNat k (s - m) := by
        rw [add_assoc, fin_ofNat_add]
        have : m + (s - m) = s := by omega
        rw [this]
      rw [hEq]
      refine (cycleDist_fin_add_le _ _).trans ?_
      simp [Nat.mod_eq_of_lt (by omega : s - m < k)]
    · rw [cycleDist_comm]
      have hEq : i₀ - Fin.ofNat k (s - 1) =
          (i₀ - Fin.ofNat k (m - 1)) - Fin.ofNat k (s - m) := by
        rw [sub_sub, fin_ofNat_add]
        have : m - 1 + (s - m) = s - 1 := by omega
        rw [this]
      rw [hEq]
      refine (cycleDist_fin_sub_le _ _).trans ?_
      simp [Nat.mod_eq_of_lt (by omega : s - m < k)]
  have hp0_le : p i₀ ≤ (n - 2) / 2 := hp_bound i₀
  let l : ℕ := n / 4 + 1 - (p i₀ + 2) / 2 + 1
  have hl_pos : 1 ≤ l := by omega
  let m : ℕ := min l s
  have hm_pos : 1 ≤ m := le_min hl_pos hs_pos
  have hm_le_s : m ≤ s := min_le_right l s
  have hm_le_l : m ≤ l := min_le_left l s
  let u : Fin n := F.orderEmb (dir m)
  have hsum_ij : k + p i₀ + p j ≤ n := by
    have hsub : ({i₀, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
    have hpair : p i₀ + p j ≤ ∑ r : Fin k, p r := by
      have h1 := Finset.sum_le_sum_of_subset (f := p) hsub
      rwa [Finset.sum_pair hj_ne.symm] at h1
    omega
  have hdist_u : ∀ x : Fin n, H.dist u x ≤ n / 4 + 1 := by
    intro x
    by_cases hxF : x ∈ F.1
    · obtain ⟨r, rfl⟩ := F.exists_orderEmb_eq hxF
      have h1 : H.dist u (F.orderEmb r) ≤ (cycleGraph k).dist (dir m) r :=
        dist_orderEmb_le_cycleGraph F hNC (dir m) r
      rw [dist_cycleGraph] at h1
      have h2 := cycleDist_le_half (dir m) r
      omega
    · have hxs : x ∈ Finset.univ \ F.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxF⟩
      rw [compl_eq_biUnion_arcFinset F, Finset.mem_biUnion] at hxs
      obtain ⟨i, _, hxi⟩ := hxs
      have hxi_cl : x ∈ closedArc F.orderEmb i := arcFinset_subset_closedArc F.orderEmb i hxi
      by_cases hi0 : i = i₀
      · rw [hi0] at hxi_cl
        have htri : H.dist u x ≤ H.dist u (F.orderEmb (dir 1)) + H.dist (F.orderEmb (dir 1)) x :=
          hconnH.dist_triangle
        have h1 : H.dist u (F.orderEmb (dir 1)) ≤ m - 1 :=
          (dist_orderEmb_le_cycleGraph F hNC (dir m) (dir 1)).trans (hdist_dir1 m hm_pos hm_le_s)
        have h2 : H.dist (F.orderEmb (dir 1)) x ≤ (p i₀ + 2) / 2 := by
          rw [H.dist_comm]
          exact dist_closedArc_le_half hn hNI hwrap F i₀ hxi_cl hdir1_mem
        omega
      · by_cases hij : i = j
        · rw [hij] at hxi_cl
          have h2 : H.dist (F.orderEmb (dir s)) x ≤ (p j + 2) / 2 := by
            rw [H.dist_comm]
            exact dist_closedArc_le_half hn hNI hwrap F j hxi_cl hdirs_mem
          have hpj_le : p j ≤ p i₀ := hi₀_max j (Finset.mem_univ j)
          by_cases hsl : s ≤ l
          · have hms : m = s := min_eq_right hsl
            have hu_eq : u = F.orderEmb (dir s) := by simp [u, hms]
            rw [hu_eq]
            omega
          · have hml : m = l := min_eq_left (by omega)
            have htri :
                H.dist u x ≤ H.dist u (F.orderEmb (dir s)) + H.dist (F.orderEmb (dir s)) x :=
              hconnH.dist_triangle
            have h1 : H.dist u (F.orderEmb (dir s)) ≤ s - m :=
              (dist_orderEmb_le_cycleGraph F hNC (dir m) (dir s)).trans
                (hdist_dirs m hm_pos hm_le_s)
            omega
        · have htri : H.dist u x ≤ H.dist u (F.orderEmb i) + H.dist (F.orderEmb i) x :=
            hconnH.dist_triangle
          have h1 : H.dist u (F.orderEmb i) ≤ k / 2 := by
            have hd := dist_orderEmb_le_cycleGraph F hNC (dir m) i
            rw [dist_cycleGraph] at hd
            exact hd.trans (cycleDist_le_half _ _)
          have h2 : H.dist (F.orderEmb i) x ≤ (p i + 2) / 2 := by
            rw [H.dist_comm]
            exact dist_closedArc_le_half hn hNI hwrap F i hxi_cl (Set.mem_insert _ _)
          by_cases hkpi : k ≤ p i
          · have hpi_le_pj : p i ≤ p j := hj_max i (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ _⟩)
            have hpi_le_p0 : p i ≤ p i₀ := hi₀_max i (Finset.mem_univ i)
            have hsum3 : k + p i₀ + p j + p i ≤ n := by
              have hsub : ({i₀, j, i} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
              have hle_sum := Finset.sum_le_sum_of_subset (f := p) hsub
              have hi0_not : i₀ ∉ ({j, i} : Finset (Fin k)) := by
                simp [hj_ne.symm, Ne.symm hi0]
              rw [Finset.sum_insert hi0_not, Finset.sum_pair (Ne.symm hij)] at hle_sum
              omega
            omega
          · omega
  obtain ⟨x_far, hx_far⟩ := hconnH.exists_dist_eq_toNat_eccent u
  have hecc_le : (H.eccent u).toNat ≤ n / 4 + 1 := hx_far ▸ hdist_u x_far
  have hrad_H : H.radius.toNat ≤ n / 4 + 1 := (hconnH.toNat_radius_le_toNat_eccent u).trans hecc_le
  rw [Iso.toNat_radius_eq hiso]
  exact hrad_H

end BoundedFaceRadius

/-! ### Example 4.1: Sharp Ladder Family Achieving `radius = ⌊n / 4⌋ + 1` -/

section LadderRadiusGraph

/-- The `n`-vertex `2`-connected outerplanar ladder graph `G_n` (`n ≥ 4`): for even `n = 2m`,
the Cartesian ladder `P_m □ P_2` with vertices ordered around its outer Hamiltonian cycle
`a_1, …, a_m, b_m, …, b_1`; for odd `n = 2m + 1`, `G_{n-1}` together with a cap vertex `0`
adjacent to `a_1` and `b_1`. -/
@[expose] def ladderRadiusGraph (n : ℕ) (_hn : 4 ≤ n) : SimpleGraph (Fin n) where
  Adj u v := (cycleGraph n).Adj u v ∨
    if Even n then u.val + v.val = n - 1 else u.val + v.val = n
  symm := ⟨fun u v h ↦ by
    rcases h with hc | hr
    · exact Or.inl hc.symm
    · refine Or.inr ?_
      split_ifs at hr ⊢ <;> omega⟩
  loopless := ⟨fun u h ↦ by
    rcases h with hc | hr
    · exact (cycleGraph n).loopless.irrefl u hc
    · split_ifs at hr with he
      · rcases he with ⟨m, hm⟩
        omega
      · rw [Nat.not_even_iff_odd] at he
        rcases he with ⟨m, hm⟩
        omega⟩

lemma ladderRadiusGraph_def (n : ℕ) (hn : 4 ≤ n) :
    ladderRadiusGraph n hn =
      { Adj := fun u v ↦ (cycleGraph n).Adj u v ∨
          if Even n then u.val + v.val = n - 1 else u.val + v.val = n
        symm := (ladderRadiusGraph n hn).symm
        loopless := (ladderRadiusGraph n hn).loopless } := rfl

@[simp]
lemma ladderRadiusGraph_adj {n : ℕ} (hn : 4 ≤ n) {u v : Fin n} :
    (ladderRadiusGraph n hn).Adj u v ↔
      (cycleGraph n).Adj u v ∨
        if Even n then u.val + v.val = n - 1 else u.val + v.val = n := Iff.rfl

/-- The canonical cyclic vertex ordering of `ladderRadiusGraph n hn` has pairwise non-crossing
edges. -/
theorem hasNoncrossingEdges_ladderRadiusGraph (n : ℕ) (hn : 4 ≤ n) :
    (ladderRadiusGraph n hn).HasNoncrossingEdges := by
  rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
  rw [Fin.lt_def] at hij hjk hkl
  have hnot_cyc_ik : ¬ (cycleGraph n).Adj i k :=
    isChordlessInterval_cycleGraph n i k (by omega) (fun ⟨_, hkn⟩ ↦ by have := l.isLt; omega)
  have hnot_cyc_jl : ¬ (cycleGraph n).Adj j l :=
    isChordlessInterval_cycleGraph n j l (by omega) (fun ⟨hj0, _⟩ ↦ by omega)
  rw [ladderRadiusGraph_adj] at hik hjl
  have hik' := hik.resolve_left hnot_cyc_ik
  have hjl' := hjl.resolve_left hnot_cyc_jl
  split_ifs at hik' hjl' <;> omega

/-- `ladderRadiusGraph n hn` is outerplanar for all `n ≥ 4`. -/
theorem isOuterplanar_ladderRadiusGraph (n : ℕ) (hn : 4 ≤ n) :
    (ladderRadiusGraph n hn).IsOuterplanar :=
  (hasNoncrossingEdges_ladderRadiusGraph n hn).isOuterplanar

/-- `ladderRadiusGraph n hn` is `2`-vertex-connected for all `n ≥ 4`. -/
theorem isVertexConnected_ladderRadiusGraph (n : ℕ) (hn : 4 ≤ n) :
    (ladderRadiusGraph n hn).IsVertexConnected 2 := by
  have hle : cycleGraph n ≤ ladderRadiusGraph n hn := fun _ _ h ↦ Or.inl h
  have h2_cyc : (cycleGraph n).IsVertexConnected 2 :=
    IsHamiltonian.isVertexConnected_two (by simpa using (by omega : 3 ≤ n))
      (isHamiltonian_cycleGraph (by omega : 3 ≤ n))
  exact h2_cyc.mono hle

private def ladderCol (n : ℕ) (x : Fin n) : ℕ :=
  if Even n then
    if x.val < n / 2 then x.val else n - 1 - x.val
  else
    if x.val = 0 then 0 else if x.val ≤ n / 2 then x.val else n - x.val

private def ladderSide (n : ℕ) (x : Fin n) : ℕ :=
  if Even n then
    if x.val < n / 2 then 0 else 1
  else
    if x.val ≤ n / 2 then 0 else 1

private lemma ladderCol_le_half {n : ℕ} (x : Fin n) :
    ladderCol n x ≤ n / 2 := by
  dsimp [ladderCol]
  have hx := x.isLt
  split_ifs with he <;> omega

private lemma ladderCol_lt_half_of_even {n : ℕ} (he : Even n) (x : Fin n) :
    ladderCol n x < n / 2 := by
  dsimp [ladderCol]
  rw [ite_eq_left_iff.mpr (fun h ↦ (h he).elim)]
  have hx := x.isLt
  rcases he with ⟨m, hm⟩
  split_ifs <;> omega

/-- Every interior face of `ladderRadiusGraph n hn` has length at most `4` (hence `3` or `4`). -/
theorem interiorFace_card_le_four_ladderRadiusGraph (n : ℕ) (hn : 4 ≤ n)
    (F : InteriorFace (ladderRadiusGraph n hn)) :
    F.1.card ≤ 4 := by
  classical
  have hNC := hasNoncrossingEdges_ladderRadiusGraph n hn
  have hFne : F.1.Nonempty := Finset.card_pos.mp (by have := F.2.1; omega)
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := Finset.exists_min_image F.1 (ladderCol n) hFne
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := Finset.exists_max_image F.1 (ladderCol n) hFne
  let cmin := ladderCol n xmin
  let cmax := ladderCol n xmax
  by_cases he : Even n
  · rcases he with ⟨m, hm⟩
    have hm2 : 2 ≤ m := by omega
    have hsplit : ∀ c, c < m →
        (∀ x ∈ F.1, c ≤ ladderCol n x) ∨ (∀ x ∈ F.1, ladderCol n x ≤ c) := by
      intro c hc
      let p : Fin n := ⟨c, by omega⟩
      let q : Fin n := ⟨n - 1 - c, by omega⟩
      have hpq : p < q := Fin.lt_def.mpr (by dsimp [p, q]; omega)
      have hadj : (ladderRadiusGraph n hn).Adj p q := by
        rw [ladderRadiusGraph_adj]
        refine Or.inr ?_
        rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨m, hm⟩).elim)]
        dsimp [p, q]
        omega
      rcases F.subset_left_or_right_of_edge hNC hpq hadj with hL | hR
      · refine Or.inl fun x hx ↦ ?_
        have h := hL x hx
        rw [Fin.le_def, Fin.le_def] at h
        dsimp [p, q, ladderCol] at h ⊢
        rw [ite_eq_left_iff.mpr (fun h' ↦ (h' ⟨m, hm⟩).elim)]
        split_ifs <;> omega
      · refine Or.inr fun x hx ↦ ?_
        have h := hR x hx
        rw [Fin.le_def, Fin.le_def] at h
        dsimp [p, q, ladderCol] at h ⊢
        rw [ite_eq_left_iff.mpr (fun h' ↦ (h' ⟨m, hm⟩).elim)]
        split_ifs <;> omega
    have hcmax_le : cmax ≤ cmin + 1 := by
      by_contra hgt
      have hcmax_lt : cmax < m := by
        have := ladderCol_lt_half_of_even ⟨m, hm⟩ xmax
        dsimp [cmax]
        omega
      rcases hsplit (cmin + 1) (by omega) with hL | hR
      · have := hL xmin hxmin_mem; omega
      · have := hR xmax hxmax_mem; omega
    let S : Finset (Fin n) :=
      Finset.univ.filter fun x ↦ ladderCol n x = cmin ∨ ladderCol n x = cmin + 1
    have hF_sub : F.1 ⊆ S := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 := hxmin x hx
      have h2 := hxmax x hx
      omega
    have hS_sub : S ⊆ {⟨cmin, by
        have := ladderCol_lt_half_of_even ⟨m, hm⟩ xmin; dsimp [cmin]; omega⟩,
        ⟨n - 1 - cmin, by omega⟩,
        ⟨min (cmin + 1) (n - 1), by omega⟩,
        ⟨n - 1 - min (cmin + 1) (n - 1), by omega⟩} := by
      intro x hx
      have hcol := (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      dsimp [ladderCol] at hcol
      rw [ite_eq_left_iff.mpr (fun h' ↦ (h' ⟨m, hm⟩).elim)] at hcol
      have hxlt := x.isLt
      split_ifs at hcol with hx_half
      · rcases hcol with h1 | h2
        · exact Or.inl (Fin.ext (by dsimp; omega))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext (by dsimp; omega))))
      · rcases hcol with h1 | h2
        · exact Or.inr (Or.inl (Fin.ext (by dsimp; omega)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext (by dsimp; omega))))
    exact (Finset.card_le_card (hF_sub.trans hS_sub)).trans (by
      calc _ ≤ _ + 1 := Finset.card_insert_le _ _
        _ ≤ _ + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ _ + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 4 := by simp)
  · have hodd := Nat.not_even_iff_odd.mp he
    rcases hodd with ⟨m, hm⟩
    have hm2 : 2 ≤ m := by omega
    have hsplit : ∀ c, 1 ≤ c → c ≤ m →
        (∀ x ∈ F.1, c ≤ ladderCol n x) ∨ (∀ x ∈ F.1, ladderCol n x ≤ c) := by
      intro c hc1 hcm
      let p : Fin n := ⟨c, by omega⟩
      let q : Fin n := ⟨n - c, by omega⟩
      have hpq : p < q := Fin.lt_def.mpr (by dsimp [p, q]; omega)
      have hadj : (ladderRadiusGraph n hn).Adj p q := by
        rw [ladderRadiusGraph_adj]
        refine Or.inr ?_
        rw [ite_eq_right_iff.mpr (fun h ↦ (he h).elim)]
        dsimp [p, q]
        omega
      rcases F.subset_left_or_right_of_edge hNC hpq hadj with hL | hR
      · refine Or.inl fun x hx ↦ ?_
        have h := hL x hx
        rw [Fin.le_def, Fin.le_def] at h
        dsimp [p, q, ladderCol] at h ⊢
        rw [ite_eq_right_iff.mpr (fun h' ↦ (he h').elim)]
        split_ifs <;> omega
      · refine Or.inr fun x hx ↦ ?_
        have h := hR x hx
        rw [Fin.le_def, Fin.le_def] at h
        dsimp [p, q, ladderCol] at h ⊢
        rw [ite_eq_right_iff.mpr (fun h' ↦ (he h').elim)]
        split_ifs <;> omega
    have hcmax_le : cmax ≤ cmin + 1 := by
      by_contra hgt
      have hcmax_le_m : cmax ≤ m := by
        have := ladderCol_le_half xmax
        dsimp [cmax]
        omega
      rcases hsplit (cmin + 1) (by omega) (by omega) with hL | hR
      · have := hL xmin hxmin_mem; omega
      · have := hR xmax hxmax_mem; omega
    let S : Finset (Fin n) :=
      Finset.univ.filter fun x ↦ ladderCol n x = cmin ∨ ladderCol n x = cmin + 1
    have hF_sub : F.1 ⊆ S := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 := hxmin x hx
      have h2 := hxmax x hx
      omega
    have hcmin_le_m : cmin ≤ m := by
      have := ladderCol_le_half xmin
      dsimp [cmin]
      omega
    have hS_sub : S ⊆ {⟨cmin, by omega⟩, ⟨(n - cmin) % n, Nat.mod_lt _ (by omega)⟩,
        ⟨min (cmin + 1) (n - 1), by omega⟩,
        ⟨(n - min (cmin + 1) (n - 1)) % n, Nat.mod_lt _ (by omega)⟩} := by
      intro x hx
      have hcol := (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      dsimp [ladderCol] at hcol
      simp only [he, ↓reduceIte] at hcol
      have hxlt := x.isLt
      split_ifs at hcol with hx0 hx_half
      · rcases hcol with h1 | h2
        · exact Or.inl (Fin.ext (by dsimp; omega))
        · exact False.elim (by omega)
      · rcases hcol with h1 | h2
        · exact Or.inl (Fin.ext (by dsimp; omega))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext (by dsimp; omega))))
      · rcases hcol with h1 | h2
        · refine Or.inr (Or.inl (Fin.ext ?_))
          dsimp
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        · refine Or.inr (Or.inr (Or.inr (Fin.ext ?_)))
          dsimp
          have hmin : min (cmin + 1) (n - 1) = cmin + 1 := by omega
          rw [hmin, Nat.mod_eq_of_lt (by omega)]
          omega
    exact (Finset.card_le_card (hF_sub.trans hS_sub)).trans (by
      calc _ ≤ _ + 1 := Finset.card_insert_le _ _
        _ ≤ _ + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ _ + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 4 := by simp)

private lemma ladderCol_dist_adj {n : ℕ} (hn : 4 ≤ n) {u v : Fin n}
    (hadj : (ladderRadiusGraph n hn).Adj u v) :
    Nat.dist (ladderCol n u) (ladderCol n v) ≤ 1 := by
  have : NeZero n := ⟨by omega⟩
  have h1 : ∀ a b : Fin n, (cycleGraph n).Adj a b →
      Nat.dist (ladderCol n a) (ladderCol n b) ≤ 1 := by
    intro a b hab
    have hstep : ∀ x y : Fin n, y = x + 1 →
        Nat.dist (ladderCol n x) (ladderCol n y) ≤ 1 := by
      intro x y hy
      have hy_val : y.val = (x.val + 1) % n := by
        rw [hy, Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)]
      have hxlt := x.isLt
      have hylt := y.isLt
      have hy_cases : (x.val + 1 < n ∧ y.val = x.val + 1) ∨ (x.val + 1 = n ∧ y.val = 0) := by
        by_cases hlt : x.val + 1 < n
        · exact Or.inl ⟨hlt, by rw [hy_val, Nat.mod_eq_of_lt hlt]⟩
        · have heq : x.val + 1 = n := by omega
          exact Or.inr ⟨heq, by rw [hy_val, heq, Nat.mod_self]⟩
      dsimp [ladderCol]
      by_cases he : Even n
      · simp only [he, ↓reduceIte]
        rcases he with ⟨m, hm⟩
        rcases hy_cases with ⟨_, hy'⟩ | ⟨hx', hy'⟩ <;>
          split_ifs <;> simp only [Nat.dist] <;> omega
      · simp only [he, ↓reduceIte]
        have hodd := Nat.not_even_iff_odd.mp he
        rcases hodd with ⟨m, hm⟩
        rcases hy_cases with ⟨_, hy'⟩ | ⟨hx', hy'⟩ <;>
          split_ifs <;> simp only [Nat.dist] <;> omega
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hab with h | h
    · exact hstep a b h
    · rw [Nat.dist_comm]; exact hstep b a h
  rw [ladderRadiusGraph_adj] at hadj
  rcases hadj with hc | hr
  · exact h1 u v hc
  · dsimp [ladderCol]
    by_cases he : Even n
    · simp only [he, ↓reduceIte] at hr ⊢
      rcases he with ⟨m, hm⟩
      split_ifs <;> simp only [Nat.dist] <;> omega
    · simp only [he, ↓reduceIte] at hr ⊢
      have hodd := Nat.not_even_iff_odd.mp he
      rcases hodd with ⟨m, hm⟩
      have hu := u.isLt; have hv := v.isLt
      split_ifs <;> simp only [Nat.dist] <;> omega

private lemma ladderCol_dist_le_walk {n : ℕ} (hn : 4 ≤ n) {u v : Fin n}
    (W : (ladderRadiusGraph n hn).Walk u v) :
    Nat.dist (ladderCol n u) (ladderCol n v) ≤ W.length := by
  induction W with
  | nil => simp
  | @cons a b c hab _ ih =>
    rw [Walk.length_cons]
    have hstep := ladderCol_dist_adj hn hab
    simp only [Nat.dist] at hstep ih ⊢
    omega

private lemma ladderCol_add_side_dist_adj {n : ℕ} (hn : 4 ≤ n) {u v : Fin n}
    (hadj : (ladderRadiusGraph n hn).Adj u v)
    (h0 : Even n ∨ (u.val ≠ 0 ∧ v.val ≠ 0)) :
    Nat.dist (ladderCol n u) (ladderCol n v) +
      Nat.dist (ladderSide n u) (ladderSide n v) ≤ 1 := by
  have : NeZero n := ⟨by omega⟩
  have hstep : ∀ x y : Fin n, y = x + 1 → (Even n ∨ (x.val ≠ 0 ∧ y.val ≠ 0)) →
      Nat.dist (ladderCol n x) (ladderCol n y) +
        Nat.dist (ladderSide n x) (ladderSide n y) ≤ 1 := by
    intro x y hy h0'
    have hy_val : y.val = (x.val + 1) % n := by
      rw [hy, Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)]
    have hxlt := x.isLt
    have hy_cases : (x.val + 1 < n ∧ y.val = x.val + 1) ∨ (x.val + 1 = n ∧ y.val = 0) := by
      by_cases hlt : x.val + 1 < n
      · exact Or.inl ⟨hlt, by rw [hy_val, Nat.mod_eq_of_lt hlt]⟩
      · have heq : x.val + 1 = n := by omega
        exact Or.inr ⟨heq, by rw [hy_val, heq, Nat.mod_self]⟩
    dsimp [ladderCol, ladderSide]
    by_cases he : Even n
    · simp only [he, ↓reduceIte]
      rcases he with ⟨m, hm⟩
      rcases hy_cases with ⟨_, hy'⟩ | ⟨hx', hy'⟩ <;>
        split_ifs <;> simp only [Nat.dist] <;> omega
    · simp only [he, ↓reduceIte]
      have hodd := Nat.not_even_iff_odd.mp he
      rcases hodd with ⟨m, hm⟩
      have hnz := h0'.resolve_left he
      rcases hy_cases with ⟨_, hy'⟩ | ⟨hx', hy'⟩ <;>
        split_ifs <;> simp only [Nat.dist] <;> omega
  rw [ladderRadiusGraph_adj] at hadj
  rcases hadj with hc | hr
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hc with h | h
    · exact hstep u v h h0
    · rw [Nat.dist_comm (ladderCol n u), Nat.dist_comm (ladderSide n u)]
      exact hstep v u h (h0.imp id fun ⟨hu, hv⟩ ↦ ⟨hv, hu⟩)
  · dsimp [ladderCol, ladderSide]
    by_cases he : Even n
    · simp only [he, ↓reduceIte] at hr ⊢
      rcases he with ⟨m, hm⟩
      split_ifs <;> simp only [Nat.dist] <;> omega
    · simp only [he, ↓reduceIte] at hr ⊢
      have hodd := Nat.not_even_iff_odd.mp he
      rcases hodd with ⟨m, hm⟩
      have hu := u.isLt; have hv := v.isLt
      split_ifs <;> simp only [Nat.dist] <;> omega

private lemma ladderCol_add_side_dist_le_walk {n : ℕ} (hn : 4 ≤ n) {u v : Fin n}
    (W : (ladderRadiusGraph n hn).Walk u v)
    (h0 : Even n ∨ ∀ z ∈ W.support, z.val ≠ 0) :
    Nat.dist (ladderCol n u) (ladderCol n v) +
      Nat.dist (ladderSide n u) (ladderSide n v) ≤ W.length := by
  induction W with
  | nil => simp
  | @cons a b c hab W' ih =>
    rw [Walk.length_cons]
    have h0_ab : Even n ∨ (a.val ≠ 0 ∧ b.val ≠ 0) :=
      h0.imp id fun h ↦
        ⟨h a (by simp), h b (by simp [Walk.start_mem_support W'])⟩
    have h0_W' : Even n ∨ ∀ z ∈ W'.support, z.val ≠ 0 :=
      h0.imp id fun h z hz ↦ h z (by simp [hz])
    have hstep := ladderCol_add_side_dist_adj hn hab h0_ab
    have hih := ih h0_W'
    simp only [Nat.dist] at hstep hih ⊢
    omega

private lemma ladderRadiusGraph_dist_le_natDist {n : ℕ} (hn : 4 ≤ n) (a b : Fin n) :
    (ladderRadiusGraph n hn).dist a b ≤ Nat.dist a.val b.val := by
  have : NeZero n := ⟨by omega⟩
  have hle : cycleGraph n ≤ ladderRadiusGraph n hn := fun _ _ h ↦ Or.inl h
  have hstep : ∀ (d : ℕ) (x : Fin n) (hxd : x.val + d < n),
      (ladderRadiusGraph n hn).dist x ⟨x.val + d, hxd⟩ ≤ d := by
    intro d
    induction d with
    | zero => intro x _; simp
    | succ d ih =>
      intro x hxd
      have hconn : (ladderRadiusGraph n hn).Connected :=
        (isVertexConnected_ladderRadiusGraph n hn).connected (by decide)
      have htri : (ladderRadiusGraph n hn).dist x ⟨x.val + (d + 1), hxd⟩ ≤
          (ladderRadiusGraph n hn).dist x ⟨x.val + d, by omega⟩ +
            (ladderRadiusGraph n hn).dist ⟨x.val + d, by omega⟩ ⟨x.val + (d + 1), hxd⟩ :=
        hconn.dist_triangle
      have hadj : (ladderRadiusGraph n hn).Adj ⟨x.val + d, by omega⟩ ⟨x.val + (d + 1), hxd⟩ := by
        apply hle
        have hEq : (⟨x.val + (d + 1), hxd⟩ : Fin n) = ⟨x.val + d, by omega⟩ + 1 := by
          ext
          change x.val + (d + 1) = (x.val + d + (1 : Fin n).val) % n
          rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n),
            Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hEq]
        exact TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ n) _
      have hd1 : (ladderRadiusGraph n hn).dist ⟨x.val + d, by omega⟩ ⟨x.val + (d + 1), hxd⟩ = 1 :=
        (ladderRadiusGraph n hn).dist_eq_one_iff_adj.mpr hadj
      have hih := ih x (by omega)
      omega
  rcases le_total a.val b.val with hab | hba
  · have hEq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin n) = b :=
      Fin.ext (by dsimp; omega)
    have h := hstep (b.val - a.val) a (by omega)
    rw [hEq] at h
    simpa [Nat.dist, Nat.sub_eq_zero_of_le hab] using h
  · have hEq : (⟨b.val + (a.val - b.val), by omega⟩ : Fin n) = a :=
      Fin.ext (by dsimp; omega)
    have h := hstep (a.val - b.val) b (by omega)
    rw [hEq, SimpleGraph.dist_comm] at h
    simpa [Nat.dist, Nat.sub_eq_zero_of_le hba] using h

/-- **Exact radius of `ladderRadiusGraph n hn`**: for all `n ≥ 4`,
`(ladderRadiusGraph n hn).radius.toNat = n / 4 + 1`. -/
theorem toNat_radius_ladderRadiusGraph (n : ℕ) (hn : 4 ≤ n) :
    (ladderRadiusGraph n hn).radius.toNat = n / 4 + 1 := by
  have hconn : (ladderRadiusGraph n hn).Connected :=
    (isVertexConnected_ladderRadiusGraph n hn).connected (by decide)
  apply le_antisymm
  · -- Upper bound: exhibit a center vertex `u₀` with eccentricity `≤ n / 4 + 1`.
    by_cases he : Even n
    · rcases he with ⟨m, hm⟩
      let u₀ : Fin n := ⟨m / 2, by omega⟩
      have hdist_u0 : ∀ x : Fin n, (ladderRadiusGraph n hn).dist u₀ x ≤ n / 4 + 1 := by
        intro x
        have hxlt := x.isLt
        by_cases hx : x.val < m
        · have h := ladderRadiusGraph_dist_le_natDist hn u₀ x
          dsimp [u₀, Nat.dist] at h ⊢
          omega
        · let y : Fin n := ⟨n - 1 - x.val, by omega⟩
          have hadj : (ladderRadiusGraph n hn).Adj y x := by
            rw [ladderRadiusGraph_adj]
            refine Or.inr ?_
            have he' : Even n := ⟨m, hm⟩
            simp only [he', ↓reduceIte]
            dsimp [y]
            omega
          have htri : (ladderRadiusGraph n hn).dist u₀ x ≤
              (ladderRadiusGraph n hn).dist u₀ y + (ladderRadiusGraph n hn).dist y x :=
            hconn.dist_triangle
          have hd1 : (ladderRadiusGraph n hn).dist y x = 1 :=
            (ladderRadiusGraph n hn).dist_eq_one_iff_adj.mpr hadj
          have h := ladderRadiusGraph_dist_le_natDist hn u₀ y
          dsimp [u₀, y, Nat.dist] at h htri hd1 ⊢
          omega
      obtain ⟨x_far, hx_far⟩ := hconn.exists_dist_eq_toNat_eccent u₀
      exact (hconn.toNat_radius_le_toNat_eccent u₀).trans (hx_far ▸ hdist_u0 x_far)
    · have hodd := Nat.not_even_iff_odd.mp he
      rcases hodd with ⟨m, hm⟩
      let u₀ : Fin n := ⟨m / 2 + 1, by omega⟩
      have hdist_u0 : ∀ x : Fin n, (ladderRadiusGraph n hn).dist u₀ x ≤ n / 4 + 1 := by
        intro x
        have hxlt := x.isLt
        by_cases hx : x.val ≤ m
        · have h := ladderRadiusGraph_dist_le_natDist hn u₀ x
          dsimp [u₀, Nat.dist] at h ⊢
          omega
        · let y : Fin n := ⟨n - x.val, by omega⟩
          have hadj : (ladderRadiusGraph n hn).Adj y x := by
            rw [ladderRadiusGraph_adj]
            refine Or.inr ?_
            simp only [he, ↓reduceIte]
            dsimp [y]
            omega
          have htri : (ladderRadiusGraph n hn).dist u₀ x ≤
              (ladderRadiusGraph n hn).dist u₀ y + (ladderRadiusGraph n hn).dist y x :=
            hconn.dist_triangle
          have hd1 : (ladderRadiusGraph n hn).dist y x = 1 :=
            (ladderRadiusGraph n hn).dist_eq_one_iff_adj.mpr hadj
          have h := ladderRadiusGraph_dist_le_natDist hn u₀ y
          dsimp [u₀, y, Nat.dist] at h htri hd1 ⊢
          omega
      obtain ⟨x_far, hx_far⟩ := hconn.exists_dist_eq_toNat_eccent u₀
      exact (hconn.toNat_radius_le_toNat_eccent u₀).trans (hx_far ▸ hdist_u0 x_far)
  · -- Lower bound: every vertex `u` has some vertex `v` at distance `≥ n / 4 + 1`.
    obtain ⟨u, _, hu_rad⟩ := hconn.exists_mem_center_toNat_eccent_eq
    rw [← hu_rad]
    suffices hfar : ∃ v : Fin n, n / 4 + 1 ≤ (ladderRadiusGraph n hn).dist u v by
      obtain ⟨v, hv⟩ := hfar
      exact hv.trans (hconn.dist_le_toNat_eccent u v)
    by_cases he : Even n
    · rcases he with ⟨m, hm⟩
      have he' : Even n := ⟨m, hm⟩
      have hdist_lb : ∀ v : Fin n,
          Nat.dist (ladderCol n u) (ladderCol n v) +
            Nat.dist (ladderSide n u) (ladderSide n v) ≤ (ladderRadiusGraph n hn).dist u v :=
        fun v ↦ by
          obtain ⟨W, hW⟩ := (hconn u v).exists_walk_length_eq_dist
          exact (ladderCol_add_side_dist_le_walk hn W (Or.inl he')).trans_eq hW
      have hult := u.isLt
      by_cases hu_half : u.val < m
      · by_cases hc : u.val < m / 2
        · refine ⟨⟨m, by omega⟩, (?_ : n / 4 + 1 ≤ _).trans (hdist_lb ⟨m, by omega⟩)⟩
          dsimp [ladderCol, ladderSide]
          simp only [he', ↓reduceIte, Nat.dist]
          split_ifs <;> omega
        · refine ⟨⟨n - 1, by omega⟩, (?_ : n / 4 + 1 ≤ _).trans (hdist_lb ⟨n - 1, by omega⟩)⟩
          dsimp [ladderCol, ladderSide]
          simp only [he', ↓reduceIte, Nat.dist]
          split_ifs <;> omega
      · by_cases hc : n - 1 - u.val < m / 2
        · refine ⟨⟨m - 1, by omega⟩, (?_ : n / 4 + 1 ≤ _).trans (hdist_lb ⟨m - 1, by omega⟩)⟩
          dsimp [ladderCol, ladderSide]
          simp only [he', ↓reduceIte, Nat.dist]
          split_ifs <;> omega
        · refine ⟨⟨0, by omega⟩, (?_ : n / 4 + 1 ≤ _).trans (hdist_lb ⟨0, by omega⟩)⟩
          dsimp [ladderCol, ladderSide]
          simp only [he', ↓reduceIte, Nat.dist]
          split_ifs <;> omega
    · have hodd := Nat.not_even_iff_odd.mp he
      rcases hodd with ⟨m, hm⟩
      have hcol_lb : ∀ a b : Fin n,
          Nat.dist (ladderCol n a) (ladderCol n b) ≤ (ladderRadiusGraph n hn).dist a b :=
        fun a b ↦ by
          obtain ⟨W, hW⟩ := (hconn a b).exists_walk_length_eq_dist
          exact (ladderCol_dist_le_walk hn W).trans_eq hW
      have hult := u.isLt
      by_cases hu0 : u.val = 0
      · refine ⟨⟨m, by omega⟩, (?_ : n / 4 + 1 ≤ _).trans (hcol_lb u ⟨m, by omega⟩)⟩
        dsimp [ladderCol]
        simp only [he, ↓reduceIte, Nat.dist]
        split_ifs <;> omega
      · by_cases hc : m / 2 + 1 ≤ ladderCol n u
        · refine ⟨⟨0, by omega⟩, (?_ : n / 4 + 1 ≤ _).trans (hcol_lb u ⟨0, by omega⟩)⟩
          have hcol0 : ladderCol n ⟨0, by omega⟩ = 0 := by
            dsimp [ladderCol]
            simp [he]
          rw [hcol0]
          simp only [Nat.dist]
          omega
        · let v : Fin n := if u.val ≤ m then ⟨m + 1, by omega⟩ else ⟨m, by omega⟩
          have hv_col : ladderCol n v = m := by
            dsimp only [v]
            split_ifs
            · dsimp [ladderCol]; simp only [he, ↓reduceIte]; split_ifs <;> omega
            · dsimp [ladderCol]; simp only [he, ↓reduceIte]; split_ifs <;> omega
          have hv_side : ladderSide n v = 1 - ladderSide n u := by
            dsimp only [v]
            split_ifs
            · dsimp [ladderSide]; simp only [he, ↓reduceIte]; split_ifs <;> omega
            · dsimp [ladderSide]; simp only [he, ↓reduceIte]; split_ifs <;> omega
          have hu_col_pos : 1 ≤ ladderCol n u := by
            dsimp [ladderCol]
            simp only [he, ↓reduceIte]
            split_ifs <;> omega
          refine ⟨v, ?_⟩
          obtain ⟨W, hW⟩ := (hconn u v).exists_walk_length_eq_dist
          rw [← hW]
          by_cases h0mem : (⟨0, by omega⟩ : Fin n) ∈ W.support
          · let hsplit := W.takeUntil ⟨0, by omega⟩ h0mem
            let hdrop := W.dropUntil ⟨0, by omega⟩ h0mem
            have hlen : hsplit.length + hdrop.length = W.length := by
              dsimp only [hsplit, hdrop]
              rw [← Walk.length_append, Walk.take_spec]
            have hcol0 : ladderCol n ⟨0, by omega⟩ = 0 := by
              dsimp [ladderCol]; simp [he]
            have hd1 : Nat.dist (ladderCol n u) 0 ≤ hsplit.length := by
              have := ladderCol_dist_le_walk hn hsplit
              rwa [hcol0] at this
            have hd2 : Nat.dist 0 m ≤ hdrop.length := by
              have := ladderCol_dist_le_walk hn hdrop
              rwa [hcol0, hv_col] at this
            simp only [Nat.dist] at hd1 hd2
            omega
          · have hno0 : ∀ z ∈ W.support, z.val ≠ 0 := by
              intro z hz hz0
              have hz_eq : z = (⟨0, by omega⟩ : Fin n) := Fin.ext hz0
              exact h0mem (hz_eq ▸ hz)
            have hlb := ladderCol_add_side_dist_le_walk hn W (Or.inr hno0)
            rw [hv_col, hv_side] at hlb
            have hside_le : ladderSide n u ≤ 1 := by
              dsimp [ladderSide]; split_ifs <;> omega
            simp only [Nat.dist] at hlb
            omega

end LadderRadiusGraph

/-! ### Interior-Face Lower Bound on Radius -/

section InteriorFaceLowerBound

private lemma dist_of_mem_arcFinset_ge_min {n : ℕ} {H : SimpleGraph (Fin n)}
    (hNC : H.HasNoncrossingEdges) (F : InteriorFace H) (i : Fin F.1.card)
    {a b : Fin n} (W : H.Walk a b) (ha : a ∈ arcFinset F.orderEmb i)
    (hb : b ∉ arcFinset F.orderEmb i) :
    1 + min (H.dist (F.orderEmb i) b) (H.dist (F.orderEmb (arcNext i)) b) ≤ W.length := by
  induction W with
  | nil => exact (hb ha).elim
  | @cons x y z hxy W' ih =>
    rw [Walk.length_cons]
    have hy := not_adj_of_mem_arcFinset_notMem_closedArc hNC F i ha hxy
    rcases mem_closedArc_iff.mp hy with rfl | rfl | hy_arc
    · have := H.dist_le W'
      omega
    · have := H.dist_le W'
      omega
    · have := ih hy_arc hb
      omega

private lemma cycleDist_antipode_eq {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) :
    cycleDist k i (i + Fin.ofNat k (k / 2)) = k / 2 := by
  rw [cycleDist_def]
  have h1 : (i + Fin.ofNat k (k / 2) - i).val = k / 2 := by
    have hsub : i + Fin.ofNat k (k / 2) - i = Fin.ofNat k (k / 2) := by abel
    rw [hsub, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h2 : (i - (i + Fin.ofNat k (k / 2))).val = k - k / 2 := by
    have hsub : i - (i + Fin.ofNat k (k / 2)) = -Fin.ofNat k (k / 2) := by abel
    rw [hsub, Fin.val_neg]
    have hne : Fin.ofNat k (k / 2) ≠ 0 := by
      intro h
      have hval := congrArg Fin.val h
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hval
      omega
    simp only [hne, ↓reduceIte, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]
  omega

private lemma cycleDist_arcNext_antipode_eq {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) :
    cycleDist k (arcNext i) (i + Fin.ofNat k (k / 2)) = k / 2 - 1 := by
  rw [arcNext_eq_add_one (by omega : 1 < k), cycleDist_def]
  have hdiff : i + Fin.ofNat k (k / 2) - (i + 1) = Fin.ofNat k (k / 2 - 1) := by
    have hadd : (i + 1) + Fin.ofNat k (k / 2 - 1) = i + Fin.ofNat k (k / 2) := by
      rw [add_assoc]
      congr 1
      ext
      simp only [Fin.val_add, Fin.val_one' k, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 1 < k),
        Nat.add_mod_mod]
      have : 1 + (k / 2 - 1) = k / 2 := by omega
      rw [this]
    exact (eq_sub_of_add_eq' hadd).symm
  have h1 : (i + Fin.ofNat k (k / 2) - (i + 1)).val = k / 2 - 1 := by
    rw [hdiff, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h2 : ((i + 1) - (i + Fin.ofNat k (k / 2))).val ≥ k / 2 - 1 := by
    have hneg : (i + 1) - (i + Fin.ofNat k (k / 2)) = -Fin.ofNat k (k / 2 - 1) := by
      rw [← hdiff]; abel
    rw [hneg, Fin.val_neg]
    split_ifs with h0
    · have hval := congrArg Fin.val h0
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hval
      omega
    · rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  rw [h1]
  omega

/-- Every finite connected outerplanar graph `G` with an interior face `F` has radius at least
`F.1.card / 2`. -/
theorem half_face_div_two_le_radius {V : Type*} [Finite V] {G : SimpleGraph V}
    (hO : G.IsOuterplanar) (hconn : G.Connected) (F : InteriorFace G) :
    F.1.card / 2 ≤ G.radius.toNat := by
  let _ := Fintype.ofFinite V
  classical
  obtain ⟨e, hNC⟩ := IsOuterplanar.exists_hasNoncrossingEdges_equiv hO
  let n : ℕ := Fintype.card V
  let H : SimpleGraph (Fin n) := G.comap e.toEmbedding
  let hiso : H ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have : Nonempty (Fin n) := ⟨e.symm hconn.nonempty.some⟩
  have hconnH : H.Connected :=
    ⟨fun a b ↦ by
      obtain ⟨W⟩ := hconn (e a) (e b)
      exact ⟨(W.map hiso.symm.toHom).copy (e.symm_apply_apply a) (e.symm_apply_apply b)⟩⟩
  let F_H : InteriorFace H := (InteriorFace.congrEquiv hiso).symm F
  have hcard_eq : F_H.1.card = F.1.card := by
    simp [F_H, InteriorFace.congrEquiv_symm_apply]
  have hk3 : 3 ≤ F_H.1.card := F_H.2.1
  have : NeZero F_H.1.card := ⟨by omega⟩
  rw [Iso.toNat_radius_eq hiso, ← hcard_eq]
  obtain ⟨u, _, hu_rad⟩ := hconnH.exists_mem_center_toNat_eccent_eq
  rw [← hu_rad]
  by_cases huF : u ∈ F_H.1
  · obtain ⟨j, rfl⟩ := F_H.exists_orderEmb_eq huF
    let t : Fin F_H.1.card := j + Fin.ofNat F_H.1.card (F_H.1.card / 2)
    have hlb : F_H.1.card / 2 ≤ H.dist (F_H.orderEmb j) (F_H.orderEmb t) := by
      have h := cycleGraph_dist_le_dist_orderEmb hNC F_H j t (hconnH _ _)
      rw [dist_cycleGraph, cycleDist_antipode_eq hk3 j] at h
      exact h
    exact hlb.trans (hconnH.dist_le_toNat_eccent _ _)
  · have hus : u ∈ Finset.univ \ F_H.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huF⟩
    rw [compl_eq_biUnion_arcFinset F_H, Finset.mem_biUnion] at hus
    obtain ⟨i, _, hui⟩ := hus
    let t : Fin F_H.1.card := i + Fin.ofNat F_H.1.card (F_H.1.card / 2)
    obtain ⟨W, hW⟩ := (hconnH u (F_H.orderEmb t)).exists_walk_length_eq_dist
    have hnot : F_H.orderEmb t ∉ arcFinset F_H.orderEmb i :=
      orderEmb_notMem_arcFinset F_H.orderEmb i t
    have hwalk_lb : 1 + min (H.dist (F_H.orderEmb i) (F_H.orderEmb t))
        (H.dist (F_H.orderEmb (arcNext i)) (F_H.orderEmb t)) ≤ W.length :=
      dist_of_mem_arcFinset_ge_min hNC F_H i W hui hnot
    have hd1 : F_H.1.card / 2 ≤ H.dist (F_H.orderEmb i) (F_H.orderEmb t) := by
      have h := cycleGraph_dist_le_dist_orderEmb hNC F_H i t (hconnH _ _)
      rw [dist_cycleGraph, cycleDist_antipode_eq hk3 i] at h
      exact h
    have hd2 : F_H.1.card / 2 - 1 ≤ H.dist (F_H.orderEmb (arcNext i)) (F_H.orderEmb t) := by
      have h := cycleGraph_dist_le_dist_orderEmb hNC F_H (arcNext i) t (hconnH _ _)
      rw [dist_cycleGraph, cycleDist_arcNext_antipode_eq hk3 i] at h
      exact h
    have hlb : F_H.1.card / 2 ≤ H.dist u (F_H.orderEmb t) := by omega
    exact hlb.trans (hconnH.dist_le_toNat_eccent _ _)

/-- **Remark (Section 4)**: every finite connected outerplanar graph `G` with an interior face `F`
of length `q = F.1.card` satisfies `(q - 1) / 2 ≤ G.radius.toNat`. -/
theorem half_face_sub_one_le_radius {V : Type*} [Finite V] {G : SimpleGraph V}
    (hO : G.IsOuterplanar) (hconn : G.Connected) (F : InteriorFace G) :
    (F.1.card - 1) / 2 ≤ G.radius.toNat := by
  have h := half_face_div_two_le_radius hO hconn F
  omega

end InteriorFaceLowerBound

end Papers.arxiv_2508_10077
