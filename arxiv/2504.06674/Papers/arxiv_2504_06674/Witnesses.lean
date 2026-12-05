module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Lu, Qi Shen, "The row left rank of a
   quaternion unit gain graph in terms of maximum degree", arXiv:2504.06674,
   https://arxiv.org/abs/2504.06674. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2504_06674/README.md.
-/

public import Papers.arxiv_2504_06674.ConnectedLowerBound

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Non-Vacuity Witnesses and Sharpness Counterexamples

Concrete nontrivial quaternion witnesses and sharpness/counterexample constructions for
`Papers.arxiv_2504_06674` (`arXiv:2504.06674v1`):

- `cycleQuat`, `cycle_type1_through_type4_witnesses`: `C_4^φ` and `C_3^φ` quaternion unit gain
  cycles realizing all four cycle types of Definition 2.1 (`de:2.1`) and their exact row left
  ranks (`2, 4, 3, 2`) from `lemma_2_2` (`le:2.2`).
- `path2Quat`, `connected_maxDegree_one_witness`: connected `Δ = 1` witness (`P_2^φ`, Section 4
  remark preceding `th:4.2`).
- `kddQuat`, `kdd2Quat`, `kdd3Quat`, `kddBadQuat`, `extremal_kdd_quaternion_witnesses`: joint
  non-vacuity and sharpness for `lemma_3_1`, `theorem_3_2`, `theorem_3_3`, `theorem_4_2`, and
  `theorem_4_3`.
- `path4Quat`, `pm_tree_path4_quaternion_witness`: PM-tree witness on `P_4^φ` (`lemma_4_1`,
  `lemma_4_2`, `isPMTree_iff_rowLeftRank_eq_card`, `IsDualPendant`).
- `twoK22Quat`, `disconnected_extremal_sharpness_witness`: sharpness of connectedness in
  `theorem_4_2` and cycle/bipartite characterization in `theorem_4_3`.
- `lemma_2_10_k1_counterexample`, `lemma_2_8_k1_counterexample`: single-vertex `K_1`
  counterexamples showing the necessity of `G ≠ ⊥` in the connected cases of Lemmas 2.10 and 2.8.
-/

@[expose] public section

namespace Papers.arxiv_2504_06674

open scoped Matrix Quaternion

section Witnesses

/-- Concrete quaternion unit gain cycle `C_n^φ` on `Fin n` with gain `g` on edge `(0, n - 1)`
and `1` on all other edges. -/
def cycleQuat (n : ℕ) (g : ℍ) (hg : ‖g‖ = 1) : QuatUnitGainGraph (Fin n) :=
  QuatUnitGainGraph.mkOfLT (SimpleGraph.cycleGraph n)
    (fun u v ↦ if u.val = 0 ∧ v.val = n - 1 then g else 1)
    (fun u v _ _ ↦ by
      split_ifs
      · exact hg
      · exact norm_one)

@[simp]
theorem cycleQuat_graph (n : ℕ) (g : ℍ) (hg : ‖g‖ = 1) :
    (cycleQuat n g hg).graph = SimpleGraph.cycleGraph n := rfl

private lemma cycleQuat_canonical_walk {n : ℕ} (hn : 3 ≤ n) (g : ℍ) (hg : ‖g‖ = 1) :
    let Φ := cycleQuat n g hg
    ∃ c : Φ.graph.Walk ⟨0, by omega⟩ ⟨0, by omega⟩,
      c.IsCycle ∧ c.length = n ∧ Φ.walkGain c = g := by
  classical
  let Φ := cycleQuat n g hg
  let m := n - 3
  have hm : n = m + 3 := by omega
  let e_cast : SimpleGraph.cycleGraph (m + 3) ≃g SimpleGraph.cycleGraph n :=
    { toEquiv := finCongr hm.symm
      map_rel_iff' := by
        intro a b
        have h : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (x y : Fin k₁),
            (SimpleGraph.cycleGraph k₂).Adj (finCongr hk x) (finCongr hk y) ↔
              (SimpleGraph.cycleGraph k₁).Adj x y := by
          intro k₁ k₂ hk x y; subst hk; rfl
        exact h hm.symm a b }
  let c0 : (SimpleGraph.cycleGraph (m + 3)).Walk 0 0 := SimpleGraph.cycleGraph.cycle m
  let c1 : (SimpleGraph.cycleGraph n).Walk (e_cast 0) (e_cast 0) := c0.map e_cast.toHom
  have hc1 : c1.IsCycle := SimpleGraph.cycleGraph.isCycle_cycle.map e_cast.injective
  have hv0 : e_cast 0 = ⟨0, by omega⟩ := rfl
  let c : Φ.graph.Walk ⟨0, by omega⟩ ⟨0, by omega⟩ := c1.copy hv0 hv0
  have hc : c.IsCycle := by
    change (c1.copy hv0 hv0).IsCycle
    have hcopy : ∀ {u₀ u₁ : Fin n} {p : (SimpleGraph.cycleGraph n).Walk u₀ u₀}
        (hp : p.IsCycle) (h : u₀ = u₁), (p.copy h h).IsCycle := by
      intro u₀ u₁ p hp h; subst h; exact hp
    exact hcopy hc1 hv0
  have hc_len : c.length = n := by
    have h0 : c0.length = m + 3 := SimpleGraph.cycleGraph.length_cycle
    have h1 : c1.length = c0.length := SimpleGraph.Walk.length_map e_cast.toHom c0
    have h2 : c.length = c1.length := SimpleGraph.Walk.length_copy c1 hv0 hv0
    omega
  have hc_getVert : ∀ i ≤ n, c.getVert i = ⟨(n - i) % n, Nat.mod_lt _ (by omega)⟩ := by
    intro i hi
    have h0 : c0.getVert i = ⟨(m + 3 - i) % (m + 3), Nat.mod_lt _ (by omega)⟩ :=
      SimpleGraph.cycleGraph.getVert_cycle (by omega)
    have hmap : c1.getVert i = e_cast (c0.getVert i) := SimpleGraph.Walk.getVert_map _ _ _
    have hcopy : c.getVert i = c1.getVert i :=
      SimpleGraph.Walk.getVert_copy c1 i hv0 hv0
    rw [hcopy, hmap, h0]
    ext
    change ((m + 3 - i) % (m + 3)) = (n - i) % n
    rw [← hm]
  have hc_wrap_adj : Φ.graph.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
    rw [show Φ.graph = SimpleGraph.cycleGraph n from QuatUnitGainGraph.mkOfLT_graph ..]
    have h : (⟨0, by omega⟩ : Fin n) =
        (⟨n - 1, by omega⟩ : Fin n) + ⟨1 % n, Nat.mod_lt _ (by omega)⟩ := by
      ext
      dsimp
      rw [Fin.val_add]
      dsimp
      rw [Nat.mod_eq_of_lt (by omega : 1 < n), show n - 1 + 1 = n by omega, Nat.mod_self]
    let _ : NeZero n := ⟨by omega⟩
    have h1 : (⟨1 % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = (1 : Fin n) :=
      Fin.ext (by simp)
    rw [h1] at h
    rw [h]
    exact (TauCeti.cycleGraph_adj_add_one hn _).symm
  have hgain_wrap : Φ.gain ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = g := by
    have hlt : (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
    have hadj_raw : (SimpleGraph.cycleGraph n).Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := hc_wrap_adj
    change (QuatUnitGainGraph.mkOfLT (SimpleGraph.cycleGraph n) _ _).gain _ _ = g
    rw [QuatUnitGainGraph.mkOfLT_gain]
    simp only [hadj_raw, hlt, ↓reduceIte]
    simp
  have hgain_down : ∀ k : ℕ, (hk : k + 1 < n) →
      Φ.gain ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ = 1 := by
    intro k hk
    have hadj_raw : (SimpleGraph.cycleGraph n).Adj ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ := by
      let _ : NeZero n := ⟨by omega⟩
      have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
      have hmod : (⟨k + 1, hk⟩ : Fin n) = (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) + 1 :=
        Fin.ext (by rw [Fin.val_add, h1]; exact (Nat.mod_eq_of_lt hk).symm)
      rw [hmod]
      exact (TauCeti.cycleGraph_adj_add_one hn _).symm
    have hnot : ¬ (⟨k + 1, hk⟩ : Fin n) < ⟨k, Nat.lt_of_succ_lt hk⟩ := by
      intro h; have := Fin.mk_lt_mk.mp h; omega
    have hlt : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) < ⟨k + 1, hk⟩ := Fin.mk_lt_mk.mpr (by omega)
    change (QuatUnitGainGraph.mkOfLT (SimpleGraph.cycleGraph n) _ _).gain _ _ = 1
    rw [QuatUnitGainGraph.mkOfLT_gain]
    simp only [hadj_raw, hnot, ↓reduceIte]
    split_ifs with h0
    · exfalso; omega
    · simp
  have hwalk_down : ∀ t (ht : t < n) {u : Fin n} (p : Φ.graph.Walk u ⟨0, by omega⟩),
      p.length = t → (∀ i ≤ t, p.getVert i = ⟨t - i, by omega⟩) → Φ.walkGain p = 1 := by
    intro t
    induction t with
    | zero =>
      intro ht u p hlen _
      cases p with
      | nil => rfl
      | cons _ _ => simp at hlen
    | succ t ih =>
      intro ht u p hlen hgv
      cases p with
      | nil => simp at hlen
      | @cons _ b _ hadj q =>
        have hu : u = ⟨t + 1, ht⟩ := by simpa using hgv 0 (Nat.zero_le _)
        have hb : b = ⟨t, Nat.lt_of_succ_lt ht⟩ := by
          have := hgv 1 (by omega)
          simpa [SimpleGraph.Walk.getVert_cons] using this
        subst hu hb
        have hqlen : q.length = t := by simpa using hlen
        have hqgv : ∀ i ≤ t, q.getVert i = ⟨t - i, by omega⟩ := fun i hi ↦ by
          have := hgv (i + 1) (by omega)
          simpa [SimpleGraph.Walk.getVert_cons, show t + 1 - (i + 1) = t - i by omega] using this
        rw [QuatUnitGainGraph.walkGain_cons, ih (Nat.lt_of_succ_lt ht) q hqlen hqgv, mul_one,
          hgain_down t ht]
  refine ⟨c, hc, hc_len, ?_⟩
  cases hc_eq : c with
  | nil =>
    exfalso
    have hlen0 : c.length = 0 := by rw [hc_eq]; rfl
    omega
  | @cons _ b _ hadj_b q =>
    have hb : b = ⟨n - 1, by omega⟩ := by
      have h1 := hc_getVert 1 (by omega)
      rw [hc_eq] at h1
      change q.getVert 0 = ⟨(n - 1) % n, Nat.mod_lt _ (by omega)⟩ at h1
      rw [SimpleGraph.Walk.getVert_zero] at h1
      rw [h1]
      ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
    subst hb
    have hqlen : q.length = n - 1 := by
      have : (SimpleGraph.Walk.cons hadj_b q).length = n := hc_eq ▸ hc_len
      rw [SimpleGraph.Walk.length_cons] at this
      omega
    have hqgv : ∀ i ≤ n - 1, q.getVert i = ⟨(n - 1) - i, by omega⟩ := fun i hi ↦ by
      have hget := hc_getVert (i + 1) (by omega)
      rw [hc_eq] at hget
      change q.getVert i = ⟨(n - (i + 1)) % n, Nat.mod_lt _ (by omega)⟩ at hget
      rw [hget]
      ext; dsimp
      rw [show n - (i + 1) = (n - 1) - i by omega, Nat.mod_eq_of_lt (by omega)]
    rw [QuatUnitGainGraph.walkGain_cons, hwalk_down (n - 1) (by omega) q hqlen hqgv, mul_one,
      hgain_wrap]

/-- Concrete `C_4^φ` and `C_3^φ` quaternion unit gain cycles witnessing all four Cycle Types
(Definition 2.1, `de:2.1`) and their exact row left ranks `2, 4, 3, 2` from `lemma_2_2`
(`le:2.2`), with nontrivial quaternion unit gains `qI, qJ : ℍ`. -/
theorem cycle_type1_through_type4_witnesses :
    let Φ₁ := cycleQuat 4 1 norm_one
    let Φ₂ := cycleQuat 4 qI norm_qI
    let Φ₃ := cycleQuat 3 (-1) (by simp)
    let Φ₄ := cycleQuat 3 qJ norm_qJ
    (∃ (v : Fin 4) (c : Φ₁.graph.Walk v v), c.IsCycle ∧ Φ₁.cycleType c = .type1 ∧
        Φ₁.rowLeftRank = 2) ∧
    (∃ (v : Fin 4) (c : Φ₂.graph.Walk v v), c.IsCycle ∧ Φ₂.cycleType c = .type2 ∧
        Φ₂.rowLeftRank = 4) ∧
    (∃ (v : Fin 3) (c : Φ₃.graph.Walk v v), c.IsCycle ∧ Φ₃.cycleType c = .type3 ∧
        Φ₃.rowLeftRank = 3) ∧
    (∃ (v : Fin 3) (c : Φ₄.graph.Walk v v), c.IsCycle ∧ Φ₄.cycleType c = .type4 ∧
        Φ₄.rowLeftRank = 2) := by
  classical
  dsimp only
  obtain ⟨c₁, hc₁, hl₁, hg₁⟩ := cycleQuat_canonical_walk (by omega : 3 ≤ 4) 1 norm_one
  obtain ⟨c₂, hc₂, hl₂, hg₂⟩ := cycleQuat_canonical_walk (by omega : 3 ≤ 4) qI norm_qI
  obtain ⟨c₃, hc₃, hl₃, hg₃⟩ := cycleQuat_canonical_walk (by omega : 3 ≤ 3) (-1 : ℍ) (by simp)
  obtain ⟨c₄, hc₄, hl₄, hg₄⟩ := cycleQuat_canonical_walk (by omega : 3 ≤ 3) qJ norm_qJ
  have ht₁ : (cycleQuat 4 1 norm_one).cycleType c₁ = .type1 := by
    rw [QuatUnitGainGraph.cycleType_def, hl₁, hg₁,
      QuatUnitGainGraph.cycleTypeOfGain_even (by decide)]
    norm_num
  have ht₂ : (cycleQuat 4 qI norm_qI).cycleType c₂ = .type2 := by
    rw [QuatUnitGainGraph.cycleType_def, hl₂, hg₂,
      QuatUnitGainGraph.cycleTypeOfGain_even (by decide)]
    have hne : qI ≠ (((-1 : ℝ) ^ (4 / 2) : ℝ) : ℍ) := fun h ↦ by
      have him := congrArg QuaternionAlgebra.imI h
      simp at him
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]
  have ht₃ : (cycleQuat 3 (-1) (by simp)).cycleType c₃ = .type3 := by
    rw [QuatUnitGainGraph.cycleType_def, hl₃, hg₃,
      QuatUnitGainGraph.cycleTypeOfGain_odd (by decide)]
    norm_num
  have ht₄ : (cycleQuat 3 qJ norm_qJ).cycleType c₄ = .type4 := by
    rw [QuatUnitGainGraph.cycleType_def, hl₄, hg₄,
      QuatUnitGainGraph.cycleTypeOfGain_odd (by decide)]
    simp
  have hr₁ := lemma_2_2 (cycleQuat 4 1 norm_one) (by omega : 3 ≤ 4)
    ⟨SimpleGraph.Iso.refl⟩ _ c₁ hc₁
  have hr₂ := lemma_2_2 (cycleQuat 4 qI norm_qI) (by omega : 3 ≤ 4)
    ⟨SimpleGraph.Iso.refl⟩ _ c₂ hc₂
  have hr₃ := lemma_2_2 (cycleQuat 3 (-1) (by simp)) (by omega : 3 ≤ 3)
    ⟨SimpleGraph.Iso.refl⟩ _ c₃ hc₃
  have hr₄ := lemma_2_2 (cycleQuat 3 qJ norm_qJ) (by omega : 3 ≤ 3)
    ⟨SimpleGraph.Iso.refl⟩ _ c₄ hc₄
  rw [ht₁] at hr₁; dsimp only at hr₁
  rw [ht₂] at hr₂; dsimp only at hr₂
  rw [ht₃] at hr₃; dsimp only at hr₃
  rw [ht₄] at hr₄; dsimp only at hr₄
  exact ⟨⟨0, c₁, hc₁, ht₁, hr₁⟩, ⟨0, c₂, hc₂, ht₂, hr₂⟩,
    ⟨0, c₃, hc₃, ht₃, hr₃⟩, ⟨0, c₄, hc₄, ht₄, hr₄⟩⟩

/-- Concrete `P_2^φ` quaternion unit gain graph with gain `qI` on its edge. -/
def path2Quat : QuatUnitGainGraph (Fin 2) :=
  QuatUnitGainGraph.mkOfLT (SimpleGraph.pathGraph 2) (fun _ _ ↦ qI) (fun _ _ _ _ ↦ norm_qI)

@[simp]
theorem path2Quat_graph : path2Quat.graph = SimpleGraph.pathGraph 2 := rfl

/-- Decidable adjacency instance for `path2Quat.graph`. -/
@[implicit_reducible]
def path2Quat_decAdj : DecidableRel path2Quat.graph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.pathGraph 2).Adj)

attribute [local instance] path2Quat_decAdj

/-- **Connected `Δ = 1` witness (`P_2^φ`)**: a connected `2`-vertex quaternion unit gain graph with
non-real gain `qI` on its unique edge has maximum degree `Δ = 1` and row left rank `r(P_2^φ) = 2`
(Section 4, remark preceding `th:4.2`), and attains equality in `theorem_3_2` and `theorem_3_3`. -/
theorem connected_maxDegree_one_witness :
    path2Quat.graph.Connected ∧ (∀ v : Fin 2, ¬ path2Quat.graph.IsIsolated v) ∧
      path2Quat.graph.maxDegree = 1 ∧ path2Quat.rowLeftRank = 2 ∧
      (path2Quat.rowLeftRank : ℚ) =
        (Fintype.card (Fin 2) : ℚ) / (path2Quat.graph.maxDegree : ℚ) := by
  have hconn : path2Quat.graph.Connected :=
    (SimpleGraph.isTree_pathGraph.mpr (by decide)).connected
  have hno_iso : ∀ v : Fin 2, ¬ path2Quat.graph.IsIsolated v := fun v hv ↦ by
    obtain ⟨w, hw⟩ := hconn.preconnected.exists_adj_of_nontrivial v
    exact hv w hw
  have hreg : path2Quat.graph.IsRegularOfDegree 1 := fun v ↦ by
    change (SimpleGraph.pathGraph 2).degree v = 1
    fin_cases v <;> decide
  have hmax : path2Quat.graph.maxDegree = 1 := hreg.maxDegree_eq
  have hr : path2Quat.rowLeftRank = 2 := by
    simpa using lemma_2_9 path2Quat ⟨SimpleGraph.Iso.refl⟩
  refine ⟨hconn, hno_iso, hmax, hr, ?_⟩
  rw [hr, hmax]
  norm_num

/-- Concrete quaternion unit gain complete bipartite graph `K_{k,k}^φ` with gains `g i j`. -/
noncomputable def kddQuat (k : ℕ) (g : Fin k → Fin k → ℍ) (hg : ∀ i j, ‖g i j‖ = 1) :
    QuatUnitGainGraph (Fin k ⊕ Fin k) where
  graph := completeBipartiteGraph (Fin k) (Fin k)
  gain u v := match u, v with
    | .inl i, .inr j => g i j
    | .inr j, .inl i => star (g i j)
    | _, _ => 0
  gain_unit := by
    intro u v h
    rcases u with i | j <;> rcases v with i' | j'
    · simp at h
    · exact hg i j'
    · simpa [Quaternion.norm_star] using hg i' j
    · simp at h
  gain_symm := by
    intro u v h
    rcases u with i | j <;> rcases v with i' | j'
    · simp at h
    · rfl
    · simp
    · simp at h
  gain_nonadj := by
    intro u v h
    rcases u with i | j <;> rcases v with i' | j'
    · rfl
    · simp at h
    · simp at h
    · rfl

@[simp]
theorem kddQuat_graph (k : ℕ) (g : Fin k → Fin k → ℍ) (hg : ∀ i j, ‖g i j‖ = 1) :
    (kddQuat k g hg).graph = completeBipartiteGraph (Fin k) (Fin k) := rfl

/-- Decidable adjacency instance for `(kddQuat k g hg).graph`. -/
@[implicit_reducible]
noncomputable def kddQuat_decAdj (k : ℕ) (g : Fin k → Fin k → ℍ) (hg : ∀ i j, ‖g i j‖ = 1) :
    DecidableRel (kddQuat k g hg).graph.Adj :=
  Classical.decRel _

attribute [local instance] kddQuat_decAdj

private lemma kddQuat_connected {k : ℕ} (hk : 1 ≤ k) (g : Fin k → Fin k → ℍ)
    (hg : ∀ i j, ‖g i j‖ = 1) :
    (kddQuat k g hg).graph.Connected := by
  let x₀ : Fin k := ⟨0, hk⟩
  have hne : Nonempty (Fin k ⊕ Fin k) := ⟨Sum.inl x₀⟩
  refine SimpleGraph.Connected.mk (fun a b ↦ ?_)
  change (completeBipartiteGraph (Fin k) (Fin k)).Reachable a b
  rcases a with i | j <;> rcases b with i' | j'
  · exact (show (completeBipartiteGraph (Fin k) (Fin k)).Adj (.inl i) (.inr x₀)
      by simp).reachable.trans
      (show (completeBipartiteGraph (Fin k) (Fin k)).Adj (.inr x₀) (.inl i') by simp).reachable
  · exact (show (completeBipartiteGraph (Fin k) (Fin k)).Adj (.inl i) (.inr j') by simp).reachable
  · exact (show (completeBipartiteGraph (Fin k) (Fin k)).Adj (.inr j) (.inl i') by simp).reachable
  · exact (show (completeBipartiteGraph (Fin k) (Fin k)).Adj (.inr j) (.inl x₀)
      by simp).reachable.trans
      (show (completeBipartiteGraph (Fin k) (Fin k)).Adj (.inl x₀) (.inr j') by simp).reachable

private lemma kddQuat_maxDegree {k : ℕ} (hk : 1 ≤ k) (g : Fin k → Fin k → ℍ)
    (hg : ∀ i j, ‖g i j‖ = 1) :
    (kddQuat k g hg).graph.maxDegree = k := by
  classical
  have : Nonempty (Fin k ⊕ Fin k) := ⟨Sum.inl ⟨0, hk⟩⟩
  have hreg : (kddQuat k g hg).graph.IsRegularOfDegree k := fun x ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    rcases x with a | b
    · have hnf : (kddQuat k g hg).graph.neighborFinset (Sum.inl a) =
          Finset.univ.image Sum.inr := by
        ext y
        rw [SimpleGraph.mem_neighborFinset, kddQuat_graph]
        rcases y with c | c <;> simp
      rw [hnf, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
        Fintype.card_fin]
    · have hnf : (kddQuat k g hg).graph.neighborFinset (Sum.inr b) =
          Finset.univ.image Sum.inl := by
        ext y
        rw [SimpleGraph.mem_neighborFinset, kddQuat_graph]
        rcases y with c | c <;> simp
      rw [hnf, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
        Fintype.card_fin]
  exact hreg.maxDegree_eq

private lemma mul_rowLeft_colLeft_type1_gain {k : ℕ} (a : Fin k → ℍ) (b : Fin k → ℍ)
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ j, ‖b j‖ = 1) :
    (kddQuat k (fun i j ↦ a i * b j)
      fun i j ↦ by rw [norm_mul, ha i, hb j, mul_one]).AllFourCyclesType1 := by
  intro u₁ v₁ u₂ v₂ _ _ h₁ h₂ h₃ h₄
  have hadj_sum : ∀ {x y : Fin k ⊕ Fin k},
      (completeBipartiteGraph (Fin k) (Fin k)).Adj x y →
      (∃ i j, x = .inl i ∧ y = .inr j) ∨ (∃ j i, x = .inr j ∧ y = .inl i) := by
    intro x y h
    rcases x with i | j <;> rcases y with i' | j'
    · simp at h
    · exact Or.inl ⟨i, j', rfl, rfl⟩
    · exact Or.inr ⟨j, i', rfl, rfl⟩
    · simp at h
  rw [QuatUnitGainGraph.isType1FourCycle_def, QuatUnitGainGraph.fourCycleGain_def]
  rcases hadj_sum h₁ with ⟨i₁, j₁, rfl, rfl⟩ | ⟨j₁, i₁, rfl, rfl⟩
  · rcases hadj_sum h₂ with ⟨_, _, habs, _⟩ | ⟨_, i₂, h1, rfl⟩
    · exact (Sum.inl_ne_inr habs.symm).elim
    · cases h1
      rcases hadj_sum h₃ with ⟨_, j₂, h2, rfl⟩ | ⟨_, _, habs, _⟩
      · cases h2
        dsimp [kddQuat]
        have ha₂ := star_mul_eq_one_of_norm_eq_one (ha i₂)
        have hb₁ := mul_star_eq_one_of_norm_eq_one (hb j₁)
        have hb₂ := mul_star_eq_one_of_norm_eq_one (hb j₂)
        calc
          a i₁ * b j₁ * star (a i₂ * b j₁) * (a i₂ * b j₂) * star (a i₁ * b j₂)
              = a i₁ * (b j₁ * star (b j₁)) * (star (a i₂) * a i₂) *
                  (b j₂ * star (b j₂)) * star (a i₁) := by
                simp only [star_mul, mul_assoc]
          _ = a i₁ * 1 * 1 * 1 * star (a i₁) := by rw [hb₁, ha₂, hb₂]
          _ = 1 := by simp [mul_star_eq_one_of_norm_eq_one (ha i₁)]
      · exact (Sum.inl_ne_inr habs).elim
  · rcases hadj_sum h₂ with ⟨_, j₂, h1, rfl⟩ | ⟨_, _, habs, _⟩
    · cases h1
      rcases hadj_sum h₃ with ⟨_, _, habs, _⟩ | ⟨_, i₂, h2, rfl⟩
      · exact (Sum.inl_ne_inr habs.symm).elim
      · cases h2
        dsimp [kddQuat]
        have ha₁ := star_mul_eq_one_of_norm_eq_one (ha i₁)
        have ha₂ := star_mul_eq_one_of_norm_eq_one (ha i₂)
        have hb₁ := star_mul_eq_one_of_norm_eq_one (hb j₁)
        have hb₂ := mul_star_eq_one_of_norm_eq_one (hb j₂)
        calc
          star (a i₁ * b j₁) * (a i₁ * b j₂) * star (a i₂ * b j₂) * (a i₂ * b j₁)
              = star (b j₁) * (star (a i₁) * a i₁) * (b j₂ * star (b j₂)) *
                  (star (a i₂) * a i₂) * b j₁ := by
                simp only [star_mul, mul_assoc]
          _ = star (b j₁) * 1 * 1 * 1 * b j₁ := by rw [ha₁, hb₂, ha₂]
          _ = 1 := by simp [hb₁]
    · exact (Sum.inl_ne_inr habs).elim

/-- First-row unit quaternion vector on `Fin 2` (`[qI, qJ]`). -/
def kdd2a : Fin 2 → ℍ := fun i ↦ if i = 0 then qI else qJ
/-- First-column unit quaternion vector on `Fin 2` (`[qK, qI]`). -/
def kdd2b : Fin 2 → ℍ := fun j ↦ if j = 0 then qK else qI
private lemma norm_kdd2a : ∀ i, ‖kdd2a i‖ = 1 := fun i ↦ by fin_cases i <;> simp [kdd2a]
private lemma norm_kdd2b : ∀ j, ‖kdd2b j‖ = 1 := fun j ↦ by fin_cases j <;> simp [kdd2b]

/-- First-row unit quaternion vector on `Fin 3` (`[1, qI, qJ]`). -/
def kdd3a : Fin 3 → ℍ | 0 => 1 | 1 => qI | 2 => qJ
/-- First-column unit quaternion vector on `Fin 3` (`[qK, qI, -qJ]`). -/
def kdd3b : Fin 3 → ℍ | 0 => qK | 1 => qI | 2 => -qJ
private lemma norm_kdd3a : ∀ i, ‖kdd3a i‖ = 1 := fun i ↦ by fin_cases i <;> simp [kdd3a]
private lemma norm_kdd3b : ∀ j, ‖kdd3b j‖ = 1 := fun j ↦ by fin_cases j <;> simp [kdd3b]

/-- Concrete Type 1 `K_{2,2}^φ` witness with gains `kdd2a i * kdd2b j`. -/
noncomputable def kdd2Quat : QuatUnitGainGraph (Fin 2 ⊕ Fin 2) :=
  kddQuat 2 (fun i j ↦ kdd2a i * kdd2b j)
    fun i j ↦ by rw [norm_mul, norm_kdd2a i, norm_kdd2b j, mul_one]

/-- Concrete Type 1 `K_{3,3}^φ` witness with gains `kdd3a i * kdd3b j`. -/
noncomputable def kdd3Quat : QuatUnitGainGraph (Fin 3 ⊕ Fin 3) :=
  kddQuat 3 (fun i j ↦ kdd3a i * kdd3b j)
    fun i j ↦ by rw [norm_mul, norm_kdd3a i, norm_kdd3b j, mul_one]

/-- Decidable adjacency instance for `kdd2Quat.graph`. -/
@[implicit_reducible]
noncomputable def kdd2Quat_decAdj : DecidableRel kdd2Quat.graph.Adj :=
  Classical.decRel _

/-- Decidable adjacency instance for `kdd3Quat.graph`. -/
@[implicit_reducible]
noncomputable def kdd3Quat_decAdj : DecidableRel kdd3Quat.graph.Adj :=
  Classical.decRel _

attribute [local instance] kdd2Quat_decAdj kdd3Quat_decAdj

/-- Concrete non-Type-1 `K_{2,2}^φ` witness with gain `qI` on edge `(inl 0, inr 0)` and `1`
elsewhere. -/
noncomputable def kddBadQuat : QuatUnitGainGraph (Fin 2 ⊕ Fin 2) :=
  kddQuat 2 (fun i j ↦ if i = 0 ∧ j = 0 then qI else 1) fun i j ↦ by split_ifs <;> simp

/-- **Joint non-vacuity and sharpness for `lemma_3_1`, `theorem_3_2`, `theorem_3_3`, `theorem_4_2`,
and `theorem_4_3`**:
- Concrete non-trivial quaternion gain `K_{2,2}^φ` (`kdd2Quat`, using `qI, qJ, qK`) has
  `AllFourCyclesType1`, `Δ = 2`, `r = 2 = n / Δ = (n - 2) / (Δ - 1)`.
- Concrete non-trivial quaternion gain `K_{3,3}^φ` (`kdd3Quat`, using `qI, qJ, qK`) has
  `AllFourCyclesType1`, `Δ = 3`, `r = 2 = n / Δ = (n - 2) / (Δ - 1)`.
- Changing one edge gain of `K_{2,2}^φ` from `1` to `qI` (`kddBadQuat`) creates a Type 2 `4`-cycle
  and makes `r ≠ 2`. -/
theorem extremal_kdd_quaternion_witnesses :
    (kdd2Quat.graph.Connected ∧ kdd2Quat.graph.maxDegree = 2 ∧ kdd2Quat.rowLeftRank = 2 ∧
      (kdd2Quat.rowLeftRank : ℚ) =
        (Fintype.card (Fin 2 ⊕ Fin 2) : ℚ) / (kdd2Quat.graph.maxDegree : ℚ) ∧
      (kdd2Quat.rowLeftRank : ℚ) =
        ((Fintype.card (Fin 2 ⊕ Fin 2) : ℚ) - 2) /
          ((kdd2Quat.graph.maxDegree : ℚ) - 1)) ∧
    (kdd3Quat.graph.Connected ∧ kdd3Quat.graph.maxDegree = 3 ∧ kdd3Quat.rowLeftRank = 2 ∧
      (kdd3Quat.rowLeftRank : ℚ) =
        (Fintype.card (Fin 3 ⊕ Fin 3) : ℚ) / (kdd3Quat.graph.maxDegree : ℚ) ∧
      (kdd3Quat.rowLeftRank : ℚ) =
        ((Fintype.card (Fin 3 ⊕ Fin 3) : ℚ) - 2) /
          ((kdd3Quat.graph.maxDegree : ℚ) - 1)) ∧
    (¬ kddBadQuat.AllFourCyclesType1 ∧ kddBadQuat.rowLeftRank ≠ 2) := by
  have h₂_t1 : kdd2Quat.AllFourCyclesType1 :=
    mul_rowLeft_colLeft_type1_gain kdd2a kdd2b norm_kdd2a norm_kdd2b
  have h₃_t1 : kdd3Quat.AllFourCyclesType1 :=
    mul_rowLeft_colLeft_type1_gain kdd3a kdd3b norm_kdd3a norm_kdd3b
  have h₂_r : kdd2Quat.rowLeftRank = 2 :=
    (lemma_3_1 (le_refl 2) (le_refl 2) kdd2Quat rfl).mpr h₂_t1
  have h₃_r : kdd3Quat.rowLeftRank = 2 :=
    (lemma_3_1 (by decide : 2 ≤ 3) (by decide : 2 ≤ 3) kdd3Quat rfl).mpr h₃_t1
  have h₂_deg : kdd2Quat.graph.maxDegree = 2 := by
    convert kddQuat_maxDegree (by decide : 1 ≤ 2) (fun i j ↦ kdd2a i * kdd2b j)
      (fun i j ↦ by rw [norm_mul, norm_kdd2a i, norm_kdd2b j, mul_one])
    rfl
  have h₃_deg : kdd3Quat.graph.maxDegree = 3 := by
    convert kddQuat_maxDegree (by decide : 1 ≤ 3) (fun i j ↦ kdd3a i * kdd3b j)
      (fun i j ↦ by rw [norm_mul, norm_kdd3a i, norm_kdd3b j, mul_one])
    rfl
  have h_bad_not : ¬ kddBadQuat.AllFourCyclesType1 := by
    intro h
    have ht := h (.inl 0) (.inr 0) (.inl 1) (.inr 1) (by decide) (by decide)
      (by simp [kddBadQuat, kddQuat]) (by simp [kddBadQuat, kddQuat])
      (by simp [kddBadQuat, kddQuat]) (by simp [kddBadQuat, kddQuat])
    rw [QuatUnitGainGraph.isType1FourCycle_def, QuatUnitGainGraph.fourCycleGain_def] at ht
    have him := congrArg QuaternionAlgebra.imI ht
    simp [kddBadQuat, kddQuat] at him
  have h_bad_ne : kddBadQuat.rowLeftRank ≠ 2 := fun h ↦
    h_bad_not ((lemma_3_1 (le_refl 2) (le_refl 2) kddBadQuat rfl).mp h)
  refine ⟨⟨kddQuat_connected (by decide : 1 ≤ 2) _ _, h₂_deg, h₂_r, ?_, ?_⟩,
    ⟨kddQuat_connected (by decide : 1 ≤ 3) _ _, h₃_deg, h₃_r, ?_, ?_⟩, h_bad_not, h_bad_ne⟩
  · rw [h₂_r, h₂_deg]; norm_num
  · rw [h₂_r, h₂_deg]; norm_num
  · rw [h₃_r, h₃_deg]; norm_num
  · rw [h₃_r, h₃_deg]; norm_num

/-- Concrete quaternion unit gain `P_4^φ` with gains `qI, qJ, qK` along its edges. -/
def path4Quat : QuatUnitGainGraph (Fin 4) :=
  QuatUnitGainGraph.mkOfLT (SimpleGraph.pathGraph 4)
    (fun i _ ↦ match i with | 0 => qI | 1 => qJ | 2 => qK | 3 => 1)
    (fun i _ _ _ ↦ by fin_cases i <;> simp)

@[simp]
theorem path4Quat_graph : path4Quat.graph = SimpleGraph.pathGraph 4 := rfl

/-- Decidable adjacency instance for `path4Quat.graph`. -/
@[implicit_reducible]
def path4Quat_decAdj : DecidableRel path4Quat.graph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.pathGraph 4).Adj)

attribute [local instance] path4Quat_decAdj

/-- Perfect matching `{(0, 1), (2, 3)}` on `pathGraph 4`. -/
def path4PM : (SimpleGraph.pathGraph 4).Subgraph where
  verts := Set.univ
  Adj a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)
  adj_sub := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [SimpleGraph.pathGraph_adj]
  edge_vert := fun _ ↦ Set.mem_univ _
  symm := ⟨by intro a b h; tauto⟩

/-- **PM-tree witness on `P_4^φ`**: non-trivial quaternion unit gains `(qI, qJ, qK)` on
`pathGraph 4` simultaneously verify `lemma_4_1` (longest-path endpoint/penultimate degrees
`1, 1, 2, 2`), `lemma_4_2` (`r = 2 m = 4`), `lemma_4_3` (`r(P_4^φ) = r(P_4) = 4`),
`isPMTree_iff_rowLeftRank_eq_card`, and `IsDualPendant` (`0` and `3`). -/
theorem pm_tree_path4_quaternion_witness :
    let hT : path4Quat.graph.IsTree := SimpleGraph.isTree_pathGraph_add_one 3
    path4PM.IsPerfectMatching ∧
      path4Quat.rowLeftRank = Fintype.card (Fin 4) ∧
      (path4Quat.graph.adjMatrix ℝ).rank = 2 * path4Quat.graph.maxMatchingSize ∧
      IsDualPendant path4Quat.graph hT path4PM 0 3 := by
  have hT : path4Quat.graph.IsTree := SimpleGraph.isTree_pathGraph_add_one 3
  have hPM : path4PM.IsPerfectMatching := by
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    intro a; fin_cases a
    · refine ⟨1, Or.inl ⟨rfl, rfl⟩, fun b hb ↦ ?_⟩; fin_cases b <;> simp_all [path4PM]
    · refine ⟨0, Or.inr (Or.inl ⟨rfl, rfl⟩), fun b hb ↦ ?_⟩
      fin_cases b <;> simp_all [path4PM]
    · refine ⟨3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun b hb ↦ ?_⟩
      fin_cases b <;> simp_all [path4PM]
    · refine ⟨2, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), fun b hb ↦ ?_⟩
      fin_cases b <;> simp_all [path4PM]
  have hr : path4Quat.rowLeftRank = Fintype.card (Fin 4) :=
    (isPMTree_iff_rowLeftRank_eq_card path4Quat hT).mp ⟨path4PM, hPM⟩
  have h42 := lemma_4_2 path4Quat.graph hT
  have hpend3 : path4Quat.graph.IsPendant (3 : Fin 4) := by
    rw [SimpleGraph.isPendant_iff]
    change (SimpleGraph.pathGraph 4).degree 3 = 1
    decide
  have halt : (hT.uniquePath (0 : Fin 4) 3).toSubgraph.spanningCoe.IsAlternating
      path4PM.spanningCoe := by
    have ha01 : path4Quat.graph.Adj (0 : Fin 4) 1 := by
      rw [path4Quat_graph, SimpleGraph.pathGraph_adj]; decide
    have ha12 : path4Quat.graph.Adj (1 : Fin 4) 2 := by
      rw [path4Quat_graph, SimpleGraph.pathGraph_adj]; decide
    have ha23 : path4Quat.graph.Adj (2 : Fin 4) 3 := by
      rw [path4Quat_graph, SimpleGraph.pathGraph_adj]; decide
    let w03 : path4Quat.graph.Walk 0 3 :=
      SimpleGraph.Walk.cons ha01 (SimpleGraph.Walk.cons ha12 (SimpleGraph.Walk.cons ha23 .nil))
    have hw_path : w03.IsPath := by
      simp only [w03, SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨⟨SimpleGraph.Walk.IsPath.nil, by decide⟩, by decide, by decide⟩,
        by decide, by decide, by decide⟩
    have huniq : ∀ (p q : path4Quat.graph.Walk 0 3), p.IsPath → q.IsPath → p = q := by
      have hsub := hT.isAcyclic.subsingleton_path (0 : Fin 4) 3
      intro p q hp hq
      exact congrArg Subtype.val
        (@Subsingleton.elim _ hsub (⟨p, hp⟩ : path4Quat.graph.Path 0 3) ⟨q, hq⟩)
    have heq : hT.uniquePath (0 : Fin 4) 3 = w03 :=
      huniq (hT.uniquePath (0 : Fin 4) 3) w03 (hT.uniquePath_isPath 0 3) hw_path
    let path4PM' : path4Quat.graph.Subgraph :=
      { verts := path4PM.verts
        Adj := path4PM.Adj
        adj_sub := path4PM.adj_sub
        edge_vert := path4PM.edge_vert
        symm := path4PM.symm }
    have hsp : path4PM.spanningCoe = path4PM'.spanningCoe := rfl
    change (hT.uniquePath (0 : Fin 4) 3).toSubgraph.spanningCoe.IsAlternating path4PM.spanningCoe
    rw [heq, hsp, hw_path.isAlternating_toSubgraph_iff]
    intro i hi
    have hlen : w03.length = 3 := rfl
    rw [hlen] at hi
    have hget0 : w03.getVert 0 = 0 := rfl
    have hget1 : w03.getVert 1 = 1 := rfl
    have hget2 : w03.getVert 2 = 2 := rfl
    have hget3 : w03.getVert 3 = 3 := rfl
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [hget0, hget1, hget2]; simp [path4PM', path4PM]
    · rw [hget1, hget2, hget3]; simp [path4PM', path4PM]
  exact ⟨hPM, hr, h42, hpend3, (by decide : (3 : Fin 4) ≠ 0), halt⟩

/-- Component graph `K_{2,2}^φ` with uniform gain `qI` on bipartite edges. -/
noncomputable def compK22Quat : QuatUnitGainGraph (Fin 2 ⊕ Fin 2) :=
  kddQuat 2 (fun _ _ ↦ qI) (fun _ _ ↦ norm_qI)

/-- Disconnected `2 K_{2,2}^φ` witness graph (`Fin 2 × (Fin 2 ⊕ Fin 2)`). -/
noncomputable def twoK22Quat : QuatUnitGainGraph (Fin 2 × (Fin 2 ⊕ Fin 2)) where
  graph :=
    { Adj := fun p q ↦ p.1 = q.1 ∧ compK22Quat.graph.Adj p.2 q.2
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun p h ↦ compK22Quat.graph.loopless.irrefl p.2 h.2⟩ }
  gain := fun p q ↦ if p.1 = q.1 then compK22Quat.gain p.2 q.2 else 0
  gain_unit := fun {p q} h ↦ by
    rw [ite_eq_left_iff.mpr fun hne ↦ (hne h.1).elim]
    exact compK22Quat.gain_unit h.2
  gain_symm := fun {p q} h ↦ by
    rw [ite_eq_left_iff.mpr fun hne ↦ (hne h.1.symm).elim,
      ite_eq_left_iff.mpr fun hne ↦ (hne h.1).elim]
    exact compK22Quat.gain_symm h.2
  gain_nonadj := fun {p q} h ↦ by
    by_cases h1 : p.1 = q.1
    · have h2 : ¬ compK22Quat.graph.Adj p.2 q.2 := fun hadj ↦ h ⟨h1, hadj⟩
      rw [ite_eq_left_iff.mpr fun hne ↦ (hne h1).elim]
      exact compK22Quat.gain_nonadj h2
    · rw [ite_eq_right_iff.mpr fun heq ↦ (h1 heq).elim]

/-- Decidable adjacency instance for `twoK22Quat.graph`. -/
@[implicit_reducible]
noncomputable def twoK22Quat_decAdj : DecidableRel twoK22Quat.graph.Adj :=
  Classical.decRel _

attribute [local instance] twoK22Quat_decAdj

/-- **Sharpness of connectedness in `theorem_4_2` and cycle/bipartite characterization in
`theorem_4_3`**:
- Disconnected `2 K_{2,2}^φ` (sum of two Type 1 `K_{2,2}^φ` components on `8` vertices with `Δ = 2`)
  has no isolated vertices and satisfies `r = 4 = 8 / 2`, strictly violating the connected bound
  `(8 - 2) / (2 - 1) = 6`.
- Connected `P_4^φ` on `4` vertices with `Δ = 2` has `r = 4 > 2 = (4 - 2) / (2 - 1)`, illustrating
  that trees with `Δ = 2` do not attain equality in `theorem_4_3`. -/
theorem disconnected_extremal_sharpness_witness :
    (¬ twoK22Quat.graph.Connected ∧ (∀ v, ¬ twoK22Quat.graph.IsIsolated v) ∧
      twoK22Quat.graph.maxDegree = 2 ∧ twoK22Quat.rowLeftRank = 4 ∧
      (twoK22Quat.rowLeftRank : ℚ) <
        ((Fintype.card (Fin 2 × (Fin 2 ⊕ Fin 2)) : ℚ) - 2) /
          ((twoK22Quat.graph.maxDegree : ℚ) - 1)) ∧
    (path4Quat.graph.Connected ∧ path4Quat.graph.maxDegree = 2 ∧
      (path4Quat.rowLeftRank : ℚ) ≠
        ((Fintype.card (Fin 4) : ℚ) - 2) / ((path4Quat.graph.maxDegree : ℚ) - 1)) := by
  classical
  have h_not_conn : ¬ twoK22Quat.graph.Connected := by
    intro hc
    obtain ⟨w⟩ := hc (0, .inl 0) (1, .inl 0)
    have hconst : ∀ {a b} (q : twoK22Quat.graph.Walk a b), a.1 = b.1 := by
      intro a b q
      induction q with
      | nil => rfl
      | cons hadj _ ih => exact hadj.1.trans ih
    have := hconst w
    simp at this
  have hno_iso : ∀ v, ¬ twoK22Quat.graph.IsIsolated v := fun ⟨k, x⟩ hv ↦ by
    rcases x with a | b
    · exact hv (k, .inr 0) ⟨rfl, by simp [compK22Quat, kddQuat]⟩
    · exact hv (k, .inl 0) ⟨rfl, by simp [compK22Quat, kddQuat]⟩
  have hdeg_disj : twoK22Quat.graph.maxDegree = 2 := by
    have hreg : twoK22Quat.graph.IsRegularOfDegree 2 := fun ⟨k, x⟩ ↦ by
      have hsub : twoK22Quat.graph.neighborFinset (k, x) =
          (compK22Quat.graph.neighborFinset x).map
            ⟨fun y ↦ (k, y), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := by
        ext ⟨k', y⟩
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map]
        constructor
        · rintro ⟨hk, hadj⟩; exact ⟨y, hadj, Prod.ext hk rfl⟩
        · rintro ⟨y', hadj, heq⟩
          obtain ⟨hk', hy⟩ := Prod.ext_iff.mp heq
          exact ⟨hk', hy ▸ hadj⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hsub, Finset.card_map,
        SimpleGraph.card_neighborFinset_eq_degree]
      rcases x with a | b
      · have hnf : compK22Quat.graph.neighborFinset (.inl a) = Finset.univ.image Sum.inr := by
          ext y
          rw [SimpleGraph.mem_neighborFinset]
          rcases y with c | c <;> simp [compK22Quat, kddQuat]
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
          Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
      · have hnf : compK22Quat.graph.neighborFinset (.inr b) = Finset.univ.image Sum.inl := by
          ext y
          rw [SimpleGraph.mem_neighborFinset]
          rcases y with c | c <;> simp [compK22Quat, kddQuat]
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
          Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
    exact hreg.maxDegree_eq
  have hcomp_t1 : compK22Quat.AllFourCyclesType1 := by
    have h := mul_rowLeft_colLeft_type1_gain (k := 2) (fun _ ↦ qI) (fun _ ↦ (1 : ℍ))
      (fun _ ↦ norm_qI) (fun _ ↦ norm_one)
    have heq : compK22Quat =
        kddQuat 2 (fun i j ↦ (fun _ : Fin 2 ↦ qI) i * (fun _ : Fin 2 ↦ (1 : ℍ)) j)
          (fun i j ↦ by rw [norm_mul, norm_qI, norm_one, mul_one]) := by
      refine QuatUnitGainGraph.ext rfl (funext fun u ↦ funext fun v ↦ ?_)
      rcases u with i | j <;> rcases v with i' | j' <;> simp [compK22Quat, kddQuat]
    exact heq ▸ h
  have hcomp_r : compK22Quat.rowLeftRank = 2 :=
    (lemma_3_1 (le_refl 2) (le_refl 2) compK22Quat rfl).mpr hcomp_t1
  have hdisj_r : twoK22Quat.rowLeftRank = 4 := by
    let e : (Fin 2 × (Fin 2 ⊕ Fin 2)) ≃ (Σ _ : Fin 2, Fin 2 ⊕ Fin 2) :=
      (Equiv.sigmaEquivProd (Fin 2) (Fin 2 ⊕ Fin 2)).symm
    let B : Fin 2 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℍ := fun _ ↦ compK22Quat.adjMatrix
    have hmat : twoK22Quat.adjMatrix.reindex e e = Matrix.blockDiagonal' B := by
      refine Matrix.ext fun ⟨k₁, x₁⟩ ⟨k₂, x₂⟩ ↦ ?_
      by_cases hk : k₁ = k₂
      · subst hk
        simp [B, e, twoK22Quat, Matrix.blockDiagonal'_apply]
      · simp [B, e, twoK22Quat, hk, Matrix.blockDiagonal'_apply]
    rw [QuatUnitGainGraph.rowLeftRank_def, ← Matrix.divRingRank_reindex twoK22Quat.adjMatrix e e,
      hmat, Matrix.divRingRank_blockDiagonal']
    simp [B, ← QuatUnitGainGraph.rowLeftRank_def, hcomp_r]
  have hp4_conn : path4Quat.graph.Connected :=
    (SimpleGraph.isTree_pathGraph_add_one 3).connected
  have hp4_deg : path4Quat.graph.maxDegree = 2 := by
    have h1 : path4Quat.graph.degree (1 : Fin 4) = 2 := by
      change (SimpleGraph.pathGraph 4).degree 1 = 2; decide
    have hle : ∀ v : Fin 4, path4Quat.graph.degree v ≤ 2 := fun v ↦ by
      change (SimpleGraph.pathGraph 4).degree v ≤ 2; fin_cases v <;> decide
    exact le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ hle)
      (h1 ▸ path4Quat.graph.degree_le_maxDegree 1)
  have hp4_r : path4Quat.rowLeftRank = 4 := pm_tree_path4_quaternion_witness.2.1
  refine ⟨⟨h_not_conn, hno_iso, hdeg_disj, hdisj_r, ?_⟩, hp4_conn, hp4_deg, ?_⟩
  · rw [hdisj_r, hdeg_disj]; norm_num
  · rw [hp4_r, hp4_deg]; norm_num

/-- Counterexample showing `G ≠ ⊥` is necessary in `lemma_2_10`: the connected `1`-vertex
simple graph `K_1 = (⊥ : SimpleGraph (Fin 1))` has rank `0`, while any induced subgraph on `0`
vertices is empty and hence not connected. -/
theorem lemma_2_10_k1_counterexample :
    let K1 : SimpleGraph (Fin 1) := ⊥
    K1.Connected ∧ (K1.adjMatrix ℝ).rank = 0 ∧
      ¬∃ s : Finset (Fin 1), s.card = (K1.adjMatrix ℝ).rank ∧
        ((K1.induce (s : Set (Fin 1))).adjMatrix ℝ).rank = (K1.adjMatrix ℝ).rank ∧
        (K1.induce (s : Set (Fin 1))).Connected := by
  classical
  let K1 : SimpleGraph (Fin 1) := ⊥
  have hconn : K1.Connected := ⟨fun a b ↦ by rw [Fin.eq_zero a, Fin.eq_zero b]⟩
  have hadj0 : K1.adjMatrix ℝ = 0 := Matrix.ext fun i j ↦ by simp [K1]
  have hrank : (K1.adjMatrix ℝ).rank = 0 := by rw [hadj0, Matrix.rank_zero]
  refine ⟨hconn, hrank, ?_⟩
  rintro ⟨s, hs_card, _, hs_conn⟩
  rw [hrank, Finset.card_eq_zero] at hs_card
  subst hs_card
  exact hs_conn.nonempty.elim fun x ↦ Finset.notMem_empty x.1 x.2

/-- Counterexample showing `Φ.graph ≠ ⊥` is necessary in `lemma_2_8_connected`: the connected
`1`-vertex quaternion unit gain graph `K_1^φ` has `rowLeftRank = 0`, while its `0`-vertex induced
subgraph is empty and hence not connected. -/
theorem lemma_2_8_k1_counterexample :
    let Φ : QuatUnitGainGraph (Fin 1) := QuatUnitGainGraph.trivial ⊥
    Φ.graph.Connected ∧ Φ.rowLeftRank = 0 ∧
      ¬∃ s : Finset (Fin 1), s.card = Φ.rowLeftRank ∧
        (Φ.induce (s : Set (Fin 1))).rowLeftRank = Φ.rowLeftRank ∧
        (Φ.graph.induce (s : Set (Fin 1))).Connected := by
  classical
  let Φ : QuatUnitGainGraph (Fin 1) := QuatUnitGainGraph.trivial ⊥
  have hconn : Φ.graph.Connected := ⟨fun a b ↦ by rw [Fin.eq_zero a, Fin.eq_zero b]⟩
  have hrank : Φ.rowLeftRank = 0 := (lemma_2_6_b Φ).mpr rfl
  refine ⟨hconn, hrank, ?_⟩
  rintro ⟨s, hs_card, _, hs_conn⟩
  rw [hrank, Finset.card_eq_zero] at hs_card
  subst hs_card
  exact hs_conn.nonempty.elim fun x ↦ Finset.notMem_empty x.1 x.2

end Witnesses

end Papers.arxiv_2504_06674
