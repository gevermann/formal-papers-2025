module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiqing Liu, Tian Xie, Qin Zhao, "Planar
   Turán number of quasi-double stars", arXiv:2507.11860, https://arxiv.org/abs/2507.11860v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11860.Defs
public import PaperLib.Combinatorics.PlanarExtremal.PlanarTuran

import Papers.arxiv_2507_11860.Preliminaries
import PaperLib.Topology.Path.Arc

/-!
# Extremal Constructions and Planar Turán Lower Bounds for Quasi-Double Stars

Formalizes the lower-bound constructions of Section 3 (lines 246–279 and Figure `figure-s15`) of
`arxiv:2507.11860`:

1. **Disjoint-replica graph `finReplicateGraph`**: edge cardinality, `H`-freeness for connected
   `H`, and horizontal-translation straight-line planar drawings for bounded-real-part straight-
   line planar graphs.
2. **Maximal planar double-fan triangulation `fanTriangulation m`**: explicit straight-line planar
   drawing in `ℂ`, `3m - 6` edge count for `3 ≤ m`, `W_{h,k}`-freeness on `h + k + 2` vertices,
   and the lower bound `ex_P(n, W_{h,k}) ≥ 3(h+k)/(h+k+2) * n` when `(h + k + 2) ∣ n` (in
   particular `ex_P(n, W_{h,k}) ≥ 9n / 4` when `h + k = 6` and `8 ∣ n`).
3. **12-vertex 5-regular planar icosahedron `icosahedronGraph` (`figure-s15`)**: degree-5
   regularity, 30 edges, integer-coordinate straight-line planar drawing in `ℂ`, `W_{h,5}`-
   freeness for all `h`, and the lower bound `ex_P(n, W_{h,5}) ≥ 5n / 2` when `12 ∣ n`.

## Main declarations

* `finReplicateGraph`, `finReplicateGraph_def`, `finReplicateGraph_adj`,
  `ncard_edgeSet_finReplicateGraph`, `free_finReplicateGraph_of_connected`,
  `isTopologicallyPlanar_finReplicateGraph_of_segment`.
* `fanTriangulation`, `fanTriangulation_def`, `fanTriangulation_adj_iff`, `fanVertex`,
  `fanVertex_def`, `isPlanarDrawing_fanTriangulation`, `isTopologicallyPlanar_fanTriangulation`,
  `ncard_edgeSet_fanTriangulation`, `free_fanTriangulation_quasiDoubleStar`.
* `three_mul_div_le_planarExtremalNumber_of_dvd`, `le_planarExtremalNumber_of_dvd`,
  `nine_mul_div_four_le_planarExtremalNumber_of_eight_dvd`,
  `nine_div_four_mul_le_planarExtremalNumber_of_eight_dvd`.
* `icosahedronGraph`, `icosahedronGraph_def`, `instDecidableRelIcosahedronGraph`,
  `degree_icosahedronGraph`, `card_edgeFinset_icosahedronGraph`, `ncard_edgeSet_icosahedronGraph`,
  `icosahedronVertex`, `icosahedronVertex_def`, `isPlanarDrawing_icosahedronGraph`,
  `isTopologicallyPlanar_icosahedronGraph`, `free_icosahedronGraph_quasiDoubleStar`,
  `five_mul_div_two_le_planarExtremalNumber_of_twelve_dvd`,
  `five_div_two_mul_le_planarExtremalNumber_of_twelve_dvd`.

## Source correspondence

* `quasi-DS-submit.tex` Section 3, lines 246–279 and Figure
  `figure-s15` (lower bounds of Theorem `thm-h+k=6`).

## Formalization Notes

* The unconditional lower bounds `(9/4) n ≤ ex_P(n, W_{h,k})` (`h + k = 6`) and
  `(5/2) n ≤ ex_P(n, W_{2,5})` stated in Theorem `thm-h+k=6` (2)–(3) hold as exact disjoint-copy
  constructions under the divisibility hypotheses `8 ∣ n` and `12 ∣ n` used in the Section 3
  proof (lines 246–250).
-/

public section

namespace Papers.arxiv_2507_11860

open SimpleGraph Function Set

/-! ### 1. Replicated disjoint union `finReplicateGraph` and straight-line planar replicas -/

section FinReplicate

/-- The disjoint union of `r` copies of a simple graph `G` on vertex type `Fin r × V`. -/
def finReplicateGraph (r : ℕ) {V : Type*} (G : SimpleGraph V) : SimpleGraph (Fin r × V) where
  Adj p q := p.1 = q.1 ∧ G.Adj p.2 q.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.2⟩

/-- Explicit unfolding of `finReplicateGraph`. -/
lemma finReplicateGraph_def (r : ℕ) {V : Type*} (G : SimpleGraph V) :
    finReplicateGraph r G =
      { Adj := fun p q ↦ p.1 = q.1 ∧ G.Adj p.2 q.2
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.2⟩ } := by rfl

/-- Adjacency characterization in `finReplicateGraph`. -/
@[simp]
lemma finReplicateGraph_adj {r : ℕ} {V : Type*} {G : SimpleGraph V} {p q : Fin r × V} :
    (finReplicateGraph r G).Adj p q ↔ p.1 = q.1 ∧ G.Adj p.2 q.2 := by rfl

private lemma natCard_finReplicate (r : ℕ) (V : Type*) :
    Nat.card (Fin r × V) = r * Nat.card V := by
  rw [Nat.card_prod, Nat.card_fin]

/-- Edge cardinality of `finReplicateGraph r G` equals `r * G.edgeSet.ncard`. -/
theorem ncard_edgeSet_finReplicateGraph (r : ℕ) {V : Type*} (G : SimpleGraph V) :
    (finReplicateGraph r G).edgeSet.ncard = r * G.edgeSet.ncard := by
  let φ : Fin r × G.edgeSet → (finReplicateGraph r G).edgeSet := fun ⟨i, ⟨e, he⟩⟩ ↦
    ⟨e.map (Prod.mk i), by induction e using Sym2.ind with | _ u v => exact ⟨rfl, he⟩⟩
  have hbij : Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i₁, ⟨e₁, he₁⟩⟩ ⟨i₂, ⟨e₂, he₂⟩⟩ heq
      have hval : e₁.map (Prod.mk i₁) = e₂.map (Prod.mk i₂) := congrArg Subtype.val heq
      induction e₁ using Sym2.ind with | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with | _ u₂ v₂ =>
      rcases Sym2.eq_iff.mp hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; obtain ⟨_, rfl⟩ := Prod.mk.inj h2; rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; obtain ⟨_, rfl⟩ := Prod.mk.inj h2
        exact Prod.ext rfl (Subtype.ext Sym2.eq_swap)
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ p q =>
      rw [mem_edgeSet, finReplicateGraph_adj] at he
      refine ⟨⟨p.1, ⟨s(p.2, q.2), he.2⟩⟩, Subtype.ext ?_⟩
      change s((p.1, p.2), (p.1, q.2)) = s(p, q)
      rw [Prod.mk.eta, he.1, Prod.mk.eta]
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective φ hbij),
    Nat.card_prod, Nat.card_fin]

/-- If `H` is connected and `G` is `H`-free, then `finReplicateGraph r G` is `H`-free. -/
theorem free_finReplicateGraph_of_connected {W V : Type*} {H : SimpleGraph W}
    (hconn : H.Connected) (r : ℕ) {G : SimpleGraph V} (hfree : H.Free G) :
    H.Free (finReplicateGraph r G) := by
  intro ⟨f⟩
  obtain ⟨w₀⟩ := hconn.nonempty
  have hwalk : ∀ {u v : W}, H.Walk u v → (f u).1 = (f v).1 := by
    intro u v p; induction p with
    | nil => rfl
    | cons huv _ ih => exact ((finReplicateGraph_adj.mp (f.toHom.map_adj huv)).1).trans ih
  have hsame : ∀ w : W, (f w).1 = (f w₀).1 := fun w ↦
    let ⟨p⟩ := hconn.preconnected w w₀; hwalk p
  exact hfree ⟨{
    toHom := { toFun := fun w ↦ (f w).2
               map_rel' := fun huv ↦ (finReplicateGraph_adj.mp (f.toHom.map_adj huv)).2 }
    injective' := fun u v huv ↦
      f.injective (Prod.ext ((hsame u).trans (hsame v).symm) huv) }⟩

private noncomputable def replicateShift {r : ℕ} (B : ℝ) (i : Fin r) : ℂ :=
  (((i : ℕ) : ℝ) * (2 * max B 0 + 1) : ℝ)

private lemma segment_add_const (a b c : ℂ) (t : unitInterval) :
    _root_.Path.segment (a + c) (b + c) t = _root_.Path.segment a b t + c := by
  rw [_root_.Path.segment_apply, _root_.Path.segment_apply, AffineMap.lineMap_apply_module,
    AffineMap.lineMap_apply_module]
  have h1 : (1 - (t : ℝ)) • (a + c) + (t : ℝ) • (b + c) =
      ((1 - (t : ℝ)) • a + (t : ℝ) • b) + ((1 - (t : ℝ)) + (t : ℝ)) • c := by
    rw [smul_add, smul_add, add_smul]; abel
  rw [h1, sub_add_cancel, one_smul]

private lemma abs_segment_re_le {a b : ℂ} {B : ℝ} (ha : |a.re| ≤ B) (hb : |b.re| ≤ B)
    (t : unitInterval) :
    |(_root_.Path.segment a b t).re| ≤ max B 0 := by
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  obtain ⟨ha1, ha2⟩ := abs_le.mp (ha.trans (le_max_left B 0))
  obtain ⟨hb1, hb2⟩ := abs_le.mp (hb.trans (le_max_left B 0))
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  have hre : ((1 - (t : ℝ)) • a + (t : ℝ) • b).re = (1 - (t : ℝ)) * a.re + (t : ℝ) * b.re := by
    simp
  rw [hre, abs_le]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma eq_of_replicateShift_eq {r : ℕ} {B : ℝ} {z₁ z₂ : ℂ} {i j : Fin r}
    (hz₁ : |z₁.re| ≤ max B 0) (hz₂ : |z₂.re| ≤ max B 0)
    (heq : z₁ + replicateShift B i = z₂ + replicateShift B j) :
    i = j ∧ z₁ = z₂ := by
  set B' : ℝ := max B 0
  have hB' : 0 ≤ B' := le_max_right B 0
  obtain ⟨hz₁a, hz₁b⟩ := abs_le.mp hz₁
  obtain ⟨hz₂a, hz₂b⟩ := abs_le.mp hz₂
  have hre : z₁.re + (i : ℝ) * (2 * B' + 1) = z₂.re + (j : ℝ) * (2 * B' + 1) := by
    simpa [replicateShift, B'] using congrArg Complex.re heq
  have hij : i = j := by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hlt
      nlinarith
    · have hle : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hgt
      nlinarith
  subst hij
  exact ⟨rfl, add_right_cancel heq⟩

/-- Replicating a bounded-real-part straight-line planar drawing of `G` by horizontal shifts
shows that `finReplicateGraph r G` is topologically planar. -/
theorem isTopologicallyPlanar_finReplicateGraph_of_segment (r : ℕ) {V : Type*}
    {G : SimpleGraph V} {ν : V → ℂ} {B : ℝ}
    (hD : G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    (hB : ∀ v, |(ν v).re| ≤ B) :
    (finReplicateGraph r G).IsTopologicallyPlanar := by
  let ν' : Fin r × V → ℂ := fun p ↦ ν p.2 + replicateShift B p.1
  have hν_max : ∀ v, |(ν v).re| ≤ max B 0 := fun v ↦ (hB v).trans (le_max_left B 0)
  have hinj_ν' : Injective ν' := fun p q hpq ↦
    let ⟨hi, hνeq⟩ := eq_of_replicateShift_eq (hν_max p.2) (hν_max q.2) hpq
    Prod.ext hi (hD.injective_vertex hνeq)
  have hD' : (finReplicateGraph r G).IsPlanarDrawing ν'
      (fun p q _ ↦ _root_.Path.segment (ν' p) (ν' q)) := by
    refine isPlanarDrawing_iff.mpr
      ⟨hinj_ν', fun p q h ↦ _root_.Path.segment_injective_of_ne (hinj_ν'.ne h.ne), ?_, ?_, ?_⟩
    · intro p q _; rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
    · rintro ⟨i, u⟩ ⟨i', v⟩ h ⟨j, w⟩ ⟨t, ht, htw⟩
      obtain ⟨rfl, hG⟩ := finReplicateGraph_adj.mp h
      dsimp only [ν'] at htw; rw [segment_add_const] at htw
      obtain ⟨rfl, hseg⟩ :=
        eq_of_replicateShift_eq (abs_segment_re_le (hB u) (hB v) t) (hν_max w) htw
      exact hD.vertex_notMem_image_Ioo hG w ⟨t, ht, hseg⟩
    · rintro ⟨i, u⟩ ⟨i', v⟩ ⟨j, u'⟩ ⟨j', v'⟩ h h' hne
      obtain ⟨rfl, hG⟩ := finReplicateGraph_adj.mp h
      obtain ⟨rfl, hG'⟩ := finReplicateGraph_adj.mp h'
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
      dsimp only [ν'] at hst; rw [segment_add_const, segment_add_const] at hst
      obtain ⟨rfl, hseg⟩ := eq_of_replicateShift_eq
        (abs_segment_re_le (hB u) (hB v) s) (abs_segment_re_le (hB u') (hB v') t) hst.symm
      have hne_uv : s(u, v) ≠ s(u', v') := fun heq ↦ hne <|
        (Sym2.eq_iff.mp heq).elim (fun ⟨h1, h2⟩ ↦ by rw [h1, h2])
          (fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; exact Sym2.eq_swap)
      exact Set.disjoint_left.mp (hD.disjoint_image_Ioo hG hG' hne_uv)
        ⟨s, hs, rfl⟩ ⟨t, ht, hseg.symm⟩
  exact hD'.isTopologicallyPlanar

end FinReplicate

/-! ### 2. Maximal planar double-fan triangulation `fanTriangulation` -/

section FanTriangulation

private def fanOrderedAdj (a b : ℕ) : Prop :=
  (a = 0 ∧ 1 ≤ b) ∨ (a = 1 ∧ 2 ≤ b) ∨ (2 ≤ a ∧ b = a + 1)

/-- The `m`-vertex maximal planar double-fan triangulation on `Fin m`: vertices `0` and `1` are
adjacent to each other and to every spine vertex `2 ≤ k < m`, and consecutive spine vertices
`k` and `k + 1` (`2 ≤ k`) are adjacent. -/
def fanTriangulation (m : ℕ) : SimpleGraph (Fin m) where
  Adj u v := fanOrderedAdj (min u.val v.val) (max u.val v.val)
  symm := ⟨fun u v h ↦ by simpa only [Nat.min_comm, Nat.max_comm] using h⟩
  loopless := ⟨fun u h ↦ by simp only [min_self, max_self, fanOrderedAdj] at h; omega⟩

/-- Explicit unfolding of `fanTriangulation`. -/
lemma fanTriangulation_def (m : ℕ) :
    fanTriangulation m =
      { Adj := fun u v ↦
          (min u.val v.val = 0 ∧ 1 ≤ max u.val v.val) ∨
            (min u.val v.val = 1 ∧ 2 ≤ max u.val v.val) ∨
            (2 ≤ min u.val v.val ∧ max u.val v.val = min u.val v.val + 1)
        symm := ⟨fun u v h ↦ by simpa only [Nat.min_comm, Nat.max_comm] using h⟩
        loopless := ⟨fun u h ↦ by simp only [min_self, max_self] at h; omega⟩ } := by
  ext u v; rfl

/-- Adjacency characterization in `fanTriangulation m`. -/
lemma fanTriangulation_adj_iff {m : ℕ} {u v : Fin m} :
    (fanTriangulation m).Adj u v ↔
      (min u.val v.val = 0 ∧ 1 ≤ max u.val v.val) ∨
        (min u.val v.val = 1 ∧ 2 ≤ max u.val v.val) ∨
        (2 ≤ min u.val v.val ∧ max u.val v.val = min u.val v.val + 1) := by rfl

/-- Straight-line planar vertex placement in `ℂ` for `fanTriangulation m`: `0 ↦ i`, `1 ↦ -i`,
and `k ↦ k - 1` along the positive real axis for `2 ≤ k`. -/
noncomputable def fanVertex (m : ℕ) (i : Fin m) : ℂ :=
  if i.val = 0 then Complex.I else if i.val = 1 then -Complex.I else ((i.val - 1 : ℕ) : ℂ)

/-- Explicit unfolding of `fanVertex`. -/
lemma fanVertex_def (m : ℕ) (i : Fin m) :
    fanVertex m i =
      if i.val = 0 then Complex.I
      else if i.val = 1 then -Complex.I
      else ((i.val - 1 : ℕ) : ℂ) := by rfl

private lemma fanVertex_re_im {m : ℕ} (i : Fin m) :
    ((i.val = 0 ∧ (fanVertex m i).re = 0 ∧ (fanVertex m i).im = 1) ∨
      (i.val = 1 ∧ (fanVertex m i).re = 0 ∧ (fanVertex m i).im = -1) ∨
      (2 ≤ i.val ∧ (fanVertex m i).re = (i.val : ℝ) - 1 ∧ (fanVertex m i).im = 0)) := by
  rw [fanVertex_def]
  by_cases h0 : i.val = 0
  · rw [ite_eq_left h0]; simp [h0]
  · rw [ite_eq_right h0]
    by_cases h1 : i.val = 1
    · rw [ite_eq_left h1]; simp [h1]
    · rw [ite_eq_right h1]
      have hge1 : 1 ≤ i.val := by omega
      exact Or.inr (Or.inr ⟨by omega, by simp [Nat.cast_sub hge1], by simp⟩)

private lemma abs_fanVertex_re_le {m : ℕ} (i : Fin m) :
    |(fanVertex m i).re| ≤ (m : ℝ) := by
  rcases fanVertex_re_im i with ⟨_, hre, _⟩ | ⟨_, hre, _⟩ | ⟨h2, hre, _⟩
  · rw [hre, abs_zero]; positivity
  · rw [hre, abs_zero]; positivity
  · have hi2 : (2 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast h2
    have hlt : (i.val : ℝ) < (m : ℝ) := by exact_mod_cast i.isLt
    rw [hre, abs_of_nonneg (by linarith)]; linarith

private lemma injective_fanVertex (m : ℕ) : Injective (fanVertex m) := by
  intro i j hij
  have hre : (fanVertex m i).re = (fanVertex m j).re := congrArg Complex.re hij
  have him : (fanVertex m i).im = (fanVertex m j).im := congrArg Complex.im hij
  rcases fanVertex_re_im i with ⟨hi, _, him_i⟩ | ⟨hi, _, him_i⟩ | ⟨hi, hre_i, him_i⟩ <;>
    rcases fanVertex_re_im j with ⟨hj, _, him_j⟩ | ⟨hj, _, him_j⟩ | ⟨hj, hre_j, him_j⟩ <;>
    first
    | exact Fin.ext (hi.trans hj.symm)
    | linarith
    | (have hval_r : (i.val : ℝ) = (j.val : ℝ) := by linarith
       exact Fin.ext (by exact_mod_cast hval_r))

private lemma fanSegment_ordered_coords {m : ℕ} {a b : Fin m} (hlt : a.val < b.val)
    (hadj : (fanTriangulation m).Adj a b) {z : ℂ}
    (hz : z ∈ _root_.Path.segment (fanVertex m a) (fanVertex m b) '' Ioo (0 : unitInterval) 1) :
    (a.val = 0 ∧ b.val = 1 ∧ z.re = 0 ∧ -1 < z.im ∧ z.im < 1) ∨
      (a.val = 0 ∧ 2 ≤ b.val ∧ 0 < z.re ∧ 0 < z.im ∧ z.im < 1 ∧
        z.re = (1 - z.im) * ((b.val : ℝ) - 1)) ∨
      (a.val = 1 ∧ 2 ≤ b.val ∧ 0 < z.re ∧ -1 < z.im ∧ z.im < 0 ∧
        z.re = (1 + z.im) * ((b.val : ℝ) - 1)) ∨
      (2 ≤ a.val ∧ b.val = a.val + 1 ∧ z.im = 0 ∧
        (a.val : ℝ) - 1 < z.re ∧ z.re < (a.val : ℝ)) := by
  obtain ⟨t, ht, htz⟩ := hz
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] at htz
  have hre : z.re = (1 - (t : ℝ)) * (fanVertex m a).re + (t : ℝ) * (fanVertex m b).re := by
    simpa using (congrArg Complex.re htz).symm
  have him : z.im = (1 - (t : ℝ)) * (fanVertex m a).im + (t : ℝ) * (fanVertex m b).im := by
    simpa using (congrArg Complex.im htz).symm
  rw [fanTriangulation_adj_iff, Nat.min_eq_left hlt.le, Nat.max_eq_right hlt.le] at hadj
  rcases hadj with ⟨ha0, hb1⟩ | ⟨ha1, hb2⟩ | ⟨ha2, hba⟩
  · rcases (by omega : b.val = 1 ∨ 2 ≤ b.val) with hb_eq | hb2
    · rcases fanVertex_re_im a with ⟨_, hrea, hima⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> try omega
      rcases fanVertex_re_im b with ⟨h, _, _⟩ | ⟨_, hreb, himb⟩ | ⟨h, _, _⟩ <;> try omega
      rw [hrea, hreb] at hre; rw [hima, himb] at him
      exact Or.inl ⟨ha0, hb_eq, by linarith, by linarith, by linarith⟩
    · rcases fanVertex_re_im a with ⟨_, hrea, hima⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> try omega
      rcases fanVertex_re_im b with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, hreb, himb⟩ <;> try omega
      rw [hrea, hreb] at hre; rw [hima, himb] at him
      have hb_r : (2 : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast hb2
      exact Or.inr (Or.inl ⟨ha0, hb2, by nlinarith, by linarith, by linarith, by nlinarith⟩)
  · rcases fanVertex_re_im a with ⟨h, _, _⟩ | ⟨_, hrea, hima⟩ | ⟨h, _, _⟩ <;> try omega
    rcases fanVertex_re_im b with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, hreb, himb⟩ <;> try omega
    rw [hrea, hreb] at hre; rw [hima, himb] at him
    have hb_r : (2 : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast hb2
    exact Or.inr (Or.inr
      (Or.inl ⟨ha1, hb2, by nlinarith, by linarith, by linarith, by nlinarith⟩))
  · rcases fanVertex_re_im a with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, hrea, hima⟩ <;> try omega
    rcases fanVertex_re_im b with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, hreb, himb⟩ <;> try omega
    rw [hrea, hreb] at hre; rw [hima, himb] at him
    have hb_r : (b.val : ℝ) = (a.val : ℝ) + 1 := by exact_mod_cast hba
    exact Or.inr (Or.inr (Or.inr ⟨ha2, hba, by nlinarith, by nlinarith, by nlinarith⟩))

private lemma fanSegment_exists_ordered {m : ℕ} {u v : Fin m}
    (h : (fanTriangulation m).Adj u v) {z : ℂ}
    (hz : z ∈ _root_.Path.segment (fanVertex m u) (fanVertex m v) '' Ioo (0 : unitInterval) 1) :
    ∃ a b : Fin m, a.val < b.val ∧ s(a, b) = s(u, v) ∧ (fanTriangulation m).Adj a b ∧
      z ∈ _root_.Path.segment (fanVertex m a) (fanVertex m b) '' Ioo (0 : unitInterval) 1 := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h.ne) with hlt | hgt
  · exact ⟨u, v, hlt, rfl, h, hz⟩
  · refine ⟨v, u, hgt, Sym2.eq_swap, h.symm, ?_⟩
    obtain ⟨t, ht, rfl⟩ := hz
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    let s : unitInterval := ⟨1 - (t : ℝ), ⟨by linarith, by linarith⟩⟩
    refine ⟨s, ⟨Subtype.mk_lt_mk.mpr (by linarith), Subtype.mk_lt_mk.mpr (by linarith)⟩, ?_⟩
    rw [_root_.Path.segment_apply, _root_.Path.segment_apply, AffineMap.lineMap_apply_module,
      AffineMap.lineMap_apply_module]
    change (1 - (1 - (t : ℝ))) • fanVertex m v + (1 - (t : ℝ)) • fanVertex m u = _
    rw [sub_sub_cancel, add_comm]

/-- Explicit straight-line planar drawing of `fanTriangulation m` in `ℂ`. -/
theorem isPlanarDrawing_fanTriangulation (m : ℕ) :
    (fanTriangulation m).IsPlanarDrawing (fanVertex m)
      (fun u v _ ↦ _root_.Path.segment (fanVertex m u) (fanVertex m v)) := by
  refine isPlanarDrawing_iff.mpr
    ⟨injective_fanVertex m,
      fun u v h ↦ _root_.Path.segment_injective_of_ne ((injective_fanVertex m).ne h.ne),
      ?_, ?_, ?_⟩
  · intro u v _; rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
  · intro u v h w hz
    obtain ⟨a, b, hlt, _, hab, hz'⟩ := fanSegment_exists_ordered h hz
    have hcoords := fanSegment_ordered_coords hlt hab hz'
    rcases fanVertex_re_im w with ⟨_, hrew, himw⟩ | ⟨_, hrew, himw⟩ | ⟨hw2, hrew, himw⟩
    · rcases hcoords with ⟨_, _, _, _, h1⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ |
        ⟨_, _, h1, _, _⟩ <;> linarith
    · rcases hcoords with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨_, _, _, h1, _, _⟩ |
        ⟨_, _, h1, _, _⟩ <;> linarith
    · have hw_r : (2 : ℝ) ≤ (w.val : ℝ) := by exact_mod_cast hw2
      rcases hcoords with ⟨_, _, h1, _, _⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨_, _, _, _, h1, _⟩ |
        ⟨_, _, _, h1, h2⟩ <;> try linarith
      have hlt1 : a.val < w.val := by exact_mod_cast (show (a.val : ℝ) < (w.val : ℝ) by linarith)
      have hlt2 : w.val < a.val + 1 := by
        exact_mod_cast (show (w.val : ℝ) < (a.val : ℝ) + 1 by linarith)
      omega
  · intro u v u' v' h h' hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨a, b, hlt, hs₁, hab, hz₁'⟩ := fanSegment_exists_ordered h hz₁
    obtain ⟨a', b', hlt', hs₂, hab', hz₂'⟩ := fanSegment_exists_ordered h' hz₂
    have hne' : ¬ (a = a' ∧ b = b') := fun ⟨ha, hb⟩ ↦
      hne (by subst ha hb; exact hs₁.symm.trans hs₂)
    rcases fanSegment_ordered_coords hlt hab hz₁' with
      ⟨ha, hb, hre1, _, _⟩ | ⟨ha, _, _, him1_pos, him1_lt, hrel1⟩ |
        ⟨ha, _, _, him1_gt, him1_neg, hrel1⟩ | ⟨ha2, hb, him1, hre1_lo, hre1_hi⟩ <;>
    rcases fanSegment_ordered_coords hlt' hab' hz₂' with
      ⟨ha', hb', hre2, _, _⟩ | ⟨ha', _, hre2_pos, him2_pos, _, hrel2⟩ |
        ⟨ha', _, hre2_pos, _, him2_neg, hrel2⟩ | ⟨ha'2, hb', him2, hre2_lo, hre2_hi⟩ <;>
    try linarith
    · exact hne' ⟨Fin.ext (ha.trans ha'.symm), Fin.ext (hb.trans hb'.symm)⟩
    · have : (2 : ℝ) ≤ (a'.val : ℝ) := by exact_mod_cast ha'2
      linarith
    · have hb_r : (b.val : ℝ) = (b'.val : ℝ) := by nlinarith
      exact hne' ⟨Fin.ext (ha.trans ha'.symm), Fin.ext (by exact_mod_cast hb_r)⟩
    · have hb_r : (b.val : ℝ) = (b'.val : ℝ) := by nlinarith
      exact hne' ⟨Fin.ext (ha.trans ha'.symm), Fin.ext (by exact_mod_cast hb_r)⟩
    · have : (2 : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast ha2
      linarith
    · have h1 : a.val < a'.val + 1 := by
        exact_mod_cast (show (a.val : ℝ) < (a'.val : ℝ) + 1 by linarith)
      have h2 : a'.val < a.val + 1 := by
        exact_mod_cast (show (a'.val : ℝ) < (a.val : ℝ) + 1 by linarith)
      exact hne' ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- For every `m : ℕ`, `fanTriangulation m` is topologically planar. -/
theorem isTopologicallyPlanar_fanTriangulation (m : ℕ) :
    (fanTriangulation m).IsTopologicallyPlanar :=
  (isPlanarDrawing_fanTriangulation m).isTopologicallyPlanar

/-- For `3 ≤ m`, `fanTriangulation m` has `3 * m - 6` edges. -/
theorem ncard_edgeSet_fanTriangulation {m : ℕ} (hm : 3 ≤ m) :
    (fanTriangulation m).edgeSet.ncard = 3 * m - 6 := by
  let mkOrdered : ∀ a b : ℕ, a < b → (hb : b < m) → fanOrderedAdj a b →
      (fanTriangulation m).edgeSet := fun a b hlt hb hadj ↦
    ⟨s(⟨a, hlt.trans hb⟩, ⟨b, hb⟩), by
      rw [mem_edgeSet, fanTriangulation_adj_iff, Nat.min_eq_left hlt.le, Nat.max_eq_right hlt.le]
      exact hadj⟩
  let φ : Fin (m - 1) ⊕ Fin (m - 2) ⊕ Fin (m - 3) → (fanTriangulation m).edgeSet
    | .inl i => mkOrdered 0 (i.val + 1) (by omega) (by omega) (Or.inl ⟨rfl, by omega⟩)
    | .inr (.inl i) =>
        mkOrdered 1 (i.val + 2) (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, by omega⟩))
    | .inr (.inr i) =>
        mkOrdered (i.val + 2) (i.val + 3) (by omega) (by omega)
          (Or.inr (Or.inr ⟨by omega, by omega⟩))
  have hpair_eq : ∀ {a₁ b₁ a₂ b₂ : ℕ} (h1 : a₁ < b₁) (h2 : a₂ < b₂)
      (hb₁ : b₁ < m) (hb₂ : b₂ < m),
      (s(⟨a₁, h1.trans hb₁⟩, ⟨b₁, hb₁⟩) : Sym2 (Fin m)) = s(⟨a₂, h2.trans hb₂⟩, ⟨b₂, hb₂⟩) →
        a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂ h1 h2 hb₁ hb₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨congrArg Fin.val ha, congrArg Fin.val hb⟩
    · have ha' : a₁ = b₂ := congrArg Fin.val ha
      have hb' : b₁ = a₂ := congrArg Fin.val hb
      omega
  have hbij : Bijective φ := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have hval := congrArg Subtype.val hxy
      rcases x with i | i | i <;> rcases y with j | j | j <;>
        obtain ⟨ha, hb⟩ := hpair_eq (by omega) (by omega) _ _ hval <;>
        first
        | omega
        | exact congrArg Sum.inl (Fin.ext (by omega))
        | exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
        | exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega))
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ u v =>
      have hadj : (fanTriangulation m).Adj u v := he
      have hord : ∀ (a b : Fin m), a.val < b.val → (fanTriangulation m).Adj a b →
          ∃ x, (φ x).1 = s(a, b) := by
        intro a b hlt hab
        rw [fanTriangulation_adj_iff, Nat.min_eq_left hlt.le, Nat.max_eq_right hlt.le] at hab
        rcases hab with ⟨ha0, hb1⟩ | ⟨ha1, hb2⟩ | ⟨ha2, hba⟩
        · refine ⟨.inl ⟨b.val - 1, by omega⟩, ?_⟩
          change s(⟨0, _⟩, ⟨b.val - 1 + 1, _⟩) = s(a, b)
          congr 1 <;> exact Fin.ext (by dsimp; omega)
        · refine ⟨.inr (.inl ⟨b.val - 2, by omega⟩), ?_⟩
          change s(⟨1, _⟩, ⟨b.val - 2 + 2, _⟩) = s(a, b)
          congr 1 <;> exact Fin.ext (by dsimp; omega)
        · refine ⟨.inr (.inr ⟨a.val - 2, by omega⟩), ?_⟩
          change s(⟨a.val - 2 + 2, _⟩, ⟨a.val - 2 + 3, _⟩) = s(a, b)
          congr 1 <;> exact Fin.ext (by dsimp; omega)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hadj.ne) with hlt | hgt
      · obtain ⟨x, hx⟩ := hord u v hlt hadj; exact ⟨x, Subtype.ext hx⟩
      · obtain ⟨x, hx⟩ := hord v u hgt hadj.symm; exact ⟨x, Subtype.ext (hx.trans Sym2.eq_swap)⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective φ hbij)]
  simp only [Nat.card_sum, Nat.card_fin]; omega

/-- Because `W_{h,k}` has `h + k + 3` vertices, `fanTriangulation (h + k + 2)` is
`W_{h,k}`-free. -/
theorem free_fanTriangulation_quasiDoubleStar (h k : ℕ) :
    (quasiDoubleStar h k).Free (fanTriangulation (h + k + 2)) := by
  intro ⟨f⟩
  have hle := Fintype.card_le_of_injective f f.injective
  rw [card_quasiDoubleStarVertex, Fintype.card_fin] at hle; omega

/-- Integer lower bound from `n / (h + k + 2)` disjoint copies of `fanTriangulation (h + k + 2)`
when `1 ≤ h + k` and `(h + k + 2) ∣ n`. -/
theorem three_mul_div_le_planarExtremalNumber_of_dvd {h k n : ℕ}
    (hhk : 1 ≤ h + k) (hdvd : (h + k + 2) ∣ n) :
    3 * (h + k) * (n / (h + k + 2)) ≤ planarExtremalNumber n (quasiDoubleStar h k) := by
  set m := h + k + 2
  set r := n / m
  have hcard : Nat.card (Fin r × Fin m) = n := by
    rw [natCard_finReplicate, Nat.card_fin]; exact Nat.div_mul_cancel hdvd
  have hpl : (finReplicateGraph r (fanTriangulation m)).IsTopologicallyPlanar :=
    isTopologicallyPlanar_finReplicateGraph_of_segment r
      (isPlanarDrawing_fanTriangulation m) abs_fanVertex_re_le
  have hfree : (quasiDoubleStar h k).Free (finReplicateGraph r (fanTriangulation m)) :=
    free_finReplicateGraph_of_connected (connected_quasiDoubleStar h k) r
      (free_fanTriangulation_quasiDoubleStar h k)
  refine le_planarExtremalNumber_of_exists hcard hpl hfree ?_
  rw [ncard_edgeSet_finReplicateGraph, ncard_edgeSet_fanTriangulation (by omega : 3 ≤ m)]
  rw [(by omega : 3 * m - 6 = 3 * (h + k)), Nat.mul_comm]

/-- Real-valued planar Turán lower bound `3(h+k)/(h+k+2) * n ≤ ex_P(n, W_{h,k})` when
`1 ≤ h + k` and `(h + k + 2) ∣ n` (Section 3, line 246). -/
theorem le_planarExtremalNumber_of_dvd {h k n : ℕ}
    (hhk : 1 ≤ h + k) (hdvd : (h + k + 2) ∣ n) :
    (3 * ((h + k : ℕ) : ℝ) / ((h + k + 2 : ℕ) : ℝ)) * (n : ℝ) ≤
      (planarExtremalNumber n (quasiDoubleStar h k) : ℝ) := by
  have hcast : ((3 * (h + k) * (n / (h + k + 2)) : ℕ) : ℝ) ≤
      (planarExtremalNumber n (quasiDoubleStar h k) : ℝ) := by
    exact_mod_cast three_mul_div_le_planarExtremalNumber_of_dvd hhk hdvd
  have hn_r : (((h + k + 2 : ℕ) : ℝ) * ((n / (h + k + 2) : ℕ) : ℝ)) = (n : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  have hdenom : (((h + k + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
  have lhs_eq : (3 * ((h + k : ℕ) : ℝ) / ((h + k + 2 : ℕ) : ℝ)) * (n : ℝ) =
      ((3 * (h + k) * (n / (h + k + 2)) : ℕ) : ℝ) := by
    rw [← hn_r]; field_simp; push_cast; ring
  rwa [lhs_eq]

/-- Integer `h + k = 6` lower bound `9 * (n / 4) ≤ ex_P(n, W_{h,k})` when `8 ∣ n`. -/
theorem nine_mul_div_four_le_planarExtremalNumber_of_eight_dvd {h k n : ℕ}
    (hhk : h + k = 6) (hdvd : 8 ∣ n) :
    9 * (n / 4) ≤ planarExtremalNumber n (quasiDoubleStar h k) := by
  have hdvd' : (h + k + 2) ∣ n := by rwa [hhk]
  have hle := three_mul_div_le_planarExtremalNumber_of_dvd (by omega : 1 ≤ h + k) hdvd'
  obtain ⟨r, rfl⟩ := hdvd
  rw [hhk] at hle
  rwa [(by omega : 9 * (8 * r / 4) = 3 * 6 * (8 * r / (6 + 2)))]

/-- Real `h + k = 6` lower bound `(9 / 4) * n ≤ ex_P(n, W_{h,k})` when `8 ∣ n`
(Section 3, line 247, Theorem `thm-h+k=6` (2)). -/
theorem nine_div_four_mul_le_planarExtremalNumber_of_eight_dvd {h k n : ℕ}
    (hhk : h + k = 6) (hdvd : 8 ∣ n) :
    (9 / 4 : ℝ) * (n : ℝ) ≤ (planarExtremalNumber n (quasiDoubleStar h k) : ℝ) := by
  have hdvd' : (h + k + 2) ∣ n := by rwa [hhk]
  have hle := le_planarExtremalNumber_of_dvd (by omega : 1 ≤ h + k) hdvd'
  have hcoef : (3 * ((h + k : ℕ) : ℝ) / ((h + k + 2 : ℕ) : ℝ)) = (9 / 4 : ℝ) := by
    rw [hhk]; norm_num
  rwa [hcoef] at hle

end FanTriangulation

/-! ### 3. The 12-vertex 5-regular planar icosahedron `icosahedronGraph` (`figure-s15`) -/

section Icosahedron

private def icosahedronEdges : List (Fin 12 × Fin 12) :=
  [(0, 1), (1, 2), (2, 0),
   (0, 5), (5, 2), (2, 8), (8, 1), (1, 4), (4, 0),
   (0, 3), (2, 7), (1, 6),
   (3, 5), (5, 7), (7, 8), (8, 6), (6, 4), (4, 3),
   (11, 10), (10, 9), (9, 11),
   (10, 5), (9, 4), (11, 8), (3, 10), (3, 9), (11, 7), (7, 10), (11, 6), (6, 9)]

private def icosahedronAdjBool (u v : Fin 12) : Bool :=
  icosahedronEdges.any fun p ↦ (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

/-- The 12-vertex 5-regular planar icosahedron triangulation on `Fin 12` with 30 edges
(`figure-s15`). -/
def icosahedronGraph : SimpleGraph (Fin 12) where
  Adj u v := icosahedronAdjBool u v = true
  symm := ⟨(by decide : ∀ u v : Fin 12,
    icosahedronAdjBool u v = true → icosahedronAdjBool v u = true)⟩
  loopless := ⟨(by decide : ∀ u : Fin 12, ¬ (icosahedronAdjBool u u = true))⟩

/-- Explicit unfolding of `icosahedronGraph` via its undirected edge list. -/
lemma icosahedronGraph_def (u v : Fin 12) :
    icosahedronGraph.Adj u v ↔
      ∃ p ∈ ([(0, 1), (1, 2), (2, 0),
        (0, 5), (5, 2), (2, 8), (8, 1), (1, 4), (4, 0),
        (0, 3), (2, 7), (1, 6),
        (3, 5), (5, 7), (7, 8), (8, 6), (6, 4), (4, 3),
        (11, 10), (10, 9), (9, 11),
        (10, 5), (9, 4), (11, 8), (3, 10), (3, 9), (11, 7), (7, 10), (11, 6), (6, 9)] :
          List (Fin 12 × Fin 12)),
        (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u) := by
  change icosahedronAdjBool u v = true ↔ _
  simp [icosahedronAdjBool, icosahedronEdges]

/-- Decidable adjacency relation on `icosahedronGraph`. -/
instance instDecidableRelIcosahedronGraph : DecidableRel icosahedronGraph.Adj := fun u v ↦
  decidable_of_iff (∃ p ∈ ([(0, 1), (1, 2), (2, 0),
    (0, 5), (5, 2), (2, 8), (8, 1), (1, 4), (4, 0),
    (0, 3), (2, 7), (1, 6),
    (3, 5), (5, 7), (7, 8), (8, 6), (6, 4), (4, 3),
    (11, 10), (10, 9), (9, 11),
    (10, 5), (9, 4), (11, 8), (3, 10), (3, 9), (11, 7), (7, 10), (11, 6), (6, 9)] :
      List (Fin 12 × Fin 12)),
    (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u)) (icosahedronGraph_def u v).symm

/-- Every vertex of `icosahedronGraph` has degree `5`. -/
theorem degree_icosahedronGraph (v : Fin 12) : icosahedronGraph.degree v = 5 :=
  (by decide : ∀ u : Fin 12, icosahedronGraph.degree u = 5) v

/-- `icosahedronGraph` has `30` edges (`edgeFinset` form). -/
theorem card_edgeFinset_icosahedronGraph : icosahedronGraph.edgeFinset.card = 30 := by
  decide

/-- `icosahedronGraph` has `30` edges (`edgeSet.ncard` form). -/
theorem ncard_edgeSet_icosahedronGraph : icosahedronGraph.edgeSet.ncard = 30 := by
  rw [ncard_edgeSet_eq_card_edgeFinset, card_edgeFinset_icosahedronGraph]

private def icosahedronIntCoord : Fin 12 → ℤ × ℤ
  | 0 => (0, 40) | 1 => (-40, -25) | 2 => (40, -25) | 3 => (0, 13)
  | 4 => (-11, 6) | 5 => (11, 6) | 6 => (-11, -6) | 7 => (11, -6)
  | 8 => (0, -13) | 9 => (-5, 3) | 10 => (5, 3) | 11 => (0, -6)

private noncomputable def intCoordToComplex (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

/-- Straight-line planar vertex placement in `ℂ` for `icosahedronGraph` (`figure-s15`). -/
noncomputable def icosahedronVertex (i : Fin 12) : ℂ :=
  intCoordToComplex (icosahedronIntCoord i)

private lemma icosahedronVertex_eq_intCoord (i : Fin 12) :
    icosahedronVertex i = intCoordToComplex (icosahedronIntCoord i) := by rfl

/-- Explicit coordinate formula for `icosahedronVertex`. -/
lemma icosahedronVertex_def (i : Fin 12) :
    icosahedronVertex i =
      ((match i with
        | 0 => (0 : ℤ) | 1 => -40 | 2 => 40 | 3 => 0 | 4 => -11 | 5 => 11
        | 6 => -11 | 7 => 11 | 8 => 0 | 9 => -5 | 10 => 5 | 11 => 0) : ℂ) +
      ((match i with
        | 0 => (40 : ℤ) | 1 => -25 | 2 => -25 | 3 => 13 | 4 => 6 | 5 => 6
        | 6 => -6 | 7 => -6 | 8 => -13 | 9 => 3 | 10 => 3 | 11 => -6) : ℂ) * Complex.I := by
  rw [icosahedronVertex_eq_intCoord]
  fin_cases i <;> simp [intCoordToComplex, icosahedronIntCoord]

private lemma abs_icosahedronVertex_re_le (i : Fin 12) :
    |(icosahedronVertex i).re| ≤ 40 := by
  have hint : |(icosahedronIntCoord i).1| ≤ (40 : ℤ) :=
    (by decide : ∀ j : Fin 12, |(icosahedronIntCoord j).1| ≤ (40 : ℤ)) i
  have hre : (icosahedronVertex i).re = ((icosahedronIntCoord i).1 : ℝ) := by
    rw [icosahedronVertex_eq_intCoord]; simp [intCoordToComplex]
  rw [hre]; exact_mod_cast hint

private lemma injective_icosahedronVertex : Injective icosahedronVertex := by
  intro i j hij
  have hre : ((icosahedronIntCoord i).1 : ℝ) = ((icosahedronIntCoord j).1 : ℝ) := by
    simpa [icosahedronVertex_eq_intCoord, intCoordToComplex] using congrArg Complex.re hij
  have him : ((icosahedronIntCoord i).2 : ℝ) = ((icosahedronIntCoord j).2 : ℝ) := by
    simpa [icosahedronVertex_eq_intCoord, intCoordToComplex] using congrArg Complex.im hij
  have hcoord : icosahedronIntCoord i = icosahedronIntCoord j :=
    Prod.ext (by exact_mod_cast hre) (by exact_mod_cast him)
  exact (by decide : ∀ a b : Fin 12, icosahedronIntCoord a = icosahedronIntCoord b → a = b)
    i j hcoord

private def avoidOpenSeg (a b p : ℤ × ℤ) : Bool :=
  let dx := b.1 - a.1; let dy := b.2 - a.2
  let px := p.1 - a.1; let py := p.2 - a.2
  let dot := px * dx + py * dy; let len2 := dx * dx + dy * dy
  decide (0 < len2) && ((px * dy != py * dx) || !(decide (0 < dot) && decide (dot < len2)))

private lemma notMem_segment_Ioo_of_avoidOpenSeg {a b p : ℤ × ℤ}
    (h : avoidOpenSeg a b p = true) :
    intCoordToComplex p ∉
      _root_.Path.segment (intCoordToComplex a) (intCoordToComplex b) ''
        Ioo (0 : unitInterval) 1 := by
  rintro ⟨t, ht, htp⟩
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] at htp
  have hre : (1 - (t : ℝ)) * (a.1 : ℝ) + (t : ℝ) * (b.1 : ℝ) = (p.1 : ℝ) := by
    simpa [intCoordToComplex] using congrArg Complex.re htp
  have him : (1 - (t : ℝ)) * (a.2 : ℝ) + (t : ℝ) * (b.2 : ℝ) = (p.2 : ℝ) := by
    simpa [intCoordToComplex] using congrArg Complex.im htp
  unfold avoidOpenSeg at h; dsimp only at h
  set dx : ℤ := b.1 - a.1; set dy : ℤ := b.2 - a.2
  set px : ℤ := p.1 - a.1; set py : ℤ := p.2 - a.2
  set dot : ℤ := px * dx + py * dy; set len2 : ℤ := dx * dx + dy * dy
  have h1 := (Bool.and_eq_true _ _).mp h
  have hlen2_r : (0 : ℝ) < (len2 : ℝ) := by exact_mod_cast of_decide_eq_true h1.1
  have hcross_r : (px : ℝ) * (dy : ℝ) = (py : ℝ) * (dx : ℝ) := by
    dsimp only [dx, dy, px, py]; push_cast
    linear_combination ((b.1 : ℝ) - (a.1 : ℝ)) * him - ((b.2 : ℝ) - (a.2 : ℝ)) * hre
  have hdot_eq : (dot : ℝ) = (t : ℝ) * (len2 : ℝ) := by
    dsimp only [dot, len2, dx, dy, px, py]; push_cast
    linear_combination -((b.1 : ℝ) - (a.1 : ℝ)) * hre - ((b.2 : ℝ) - (a.2 : ℝ)) * him
  have hdot_pos : 0 < dot := by exact_mod_cast (show (0 : ℝ) < (dot : ℝ) by nlinarith)
  have hdot_lt : dot < len2 := by exact_mod_cast (show (dot : ℝ) < (len2 : ℝ) by nlinarith)
  rcases Bool.or_eq_true_iff.mp h1.2 with hne | hnot
  · exact (bne_iff_ne.mp hne) (by exact_mod_cast hcross_r)
  · rw [decide_eq_true hdot_pos, decide_eq_true hdot_lt] at hnot; cases hnot

private def noOpenCross (a b c d : ℤ × ℤ) : Bool :=
  let ux := b.1 - a.1; let uy := b.2 - a.2
  let vx := d.1 - c.1; let vy := d.2 - c.2
  let wx := c.1 - a.1; let wy := c.2 - a.2
  let det := ux * vy - uy * vx
  let numS := wx * vy - wy * vx; let numT := wx * uy - wy * ux
  let len2 := ux * ux + uy * uy
  let projC := wx * ux + wy * uy; let projD := (d.1 - a.1) * ux + (d.2 - a.2) * uy
  if 0 < det then
    !(decide (0 < numS) && decide (numS < det) && decide (0 < numT) && decide (numT < det))
  else if det < 0 then
    !(decide (det < numS) && decide (numS < 0) && decide (det < numT) && decide (numT < 0))
  else
    (numS != 0) || (numT != 0) ||
      (decide (0 < len2) &&
        ((decide (projC ≤ 0) && decide (projD ≤ 0)) ||
          (decide (len2 ≤ projC) && decide (len2 ≤ projD))))

private lemma disjoint_segment_Ioo_of_noOpenCross {a b c d : ℤ × ℤ}
    (h : noOpenCross a b c d = true) :
    Disjoint
      (_root_.Path.segment (intCoordToComplex a) (intCoordToComplex b) ''
        Ioo (0 : unitInterval) 1)
      (_root_.Path.segment (intCoordToComplex c) (intCoordToComplex d) ''
        Ioo (0 : unitInterval) 1) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
  have hs0 : (0 : ℝ) < (s : ℝ) := hs.1
  have hs1 : (s : ℝ) < 1 := hs.2
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  rw [_root_.Path.segment_apply, _root_.Path.segment_apply, AffineMap.lineMap_apply_module,
    AffineMap.lineMap_apply_module] at hst
  have hx : (1 - (t : ℝ)) * (c.1 : ℝ) + (t : ℝ) * (d.1 : ℝ) =
      (1 - (s : ℝ)) * (a.1 : ℝ) + (s : ℝ) * (b.1 : ℝ) := by
    simpa [intCoordToComplex] using congrArg Complex.re hst
  have hy : (1 - (t : ℝ)) * (c.2 : ℝ) + (t : ℝ) * (d.2 : ℝ) =
      (1 - (s : ℝ)) * (a.2 : ℝ) + (s : ℝ) * (b.2 : ℝ) := by
    simpa [intCoordToComplex] using congrArg Complex.im hst
  unfold noOpenCross at h; dsimp only at h
  set ux : ℤ := b.1 - a.1; set uy : ℤ := b.2 - a.2
  set vx : ℤ := d.1 - c.1; set vy : ℤ := d.2 - c.2
  set wx : ℤ := c.1 - a.1; set wy : ℤ := c.2 - a.2
  set det : ℤ := ux * vy - uy * vx
  set numS : ℤ := wx * vy - wy * vx; set numT : ℤ := wx * uy - wy * ux
  set len2 : ℤ := ux * ux + uy * uy
  set projC : ℤ := wx * ux + wy * uy; set projD : ℤ := (d.1 - a.1) * ux + (d.2 - a.2) * uy
  have hs_det : (s : ℝ) * (det : ℝ) = (numS : ℝ) := by
    dsimp only [det, numS, ux, uy, vx, vy, wx, wy]; push_cast
    linear_combination -((d.2 : ℝ) - (c.2 : ℝ)) * hx + ((d.1 : ℝ) - (c.1 : ℝ)) * hy
  have ht_det : (t : ℝ) * (det : ℝ) = (numT : ℝ) := by
    dsimp only [det, numT, ux, uy, vx, vy, wx, wy]; push_cast
    linear_combination -((b.2 : ℝ) - (a.2 : ℝ)) * hx + ((b.1 : ℝ) - (a.1 : ℝ)) * hy
  have hs_len : (s : ℝ) * (len2 : ℝ) = (1 - (t : ℝ)) * (projC : ℝ) + (t : ℝ) * (projD : ℝ) := by
    dsimp only [len2, projC, projD, ux, uy, wx, wy]; push_cast
    linear_combination -((b.1 : ℝ) - (a.1 : ℝ)) * hx - ((b.2 : ℝ) - (a.2 : ℝ)) * hy
  split_ifs at h with hpos hneg
  · have hdet_r : (0 : ℝ) < (det : ℝ) := by exact_mod_cast hpos
    have h1 : 0 < numS := by exact_mod_cast (show (0 : ℝ) < (numS : ℝ) by nlinarith)
    have h2 : numS < det := by exact_mod_cast (show (numS : ℝ) < (det : ℝ) by nlinarith)
    have h3 : 0 < numT := by exact_mod_cast (show (0 : ℝ) < (numT : ℝ) by nlinarith)
    have h4 : numT < det := by exact_mod_cast (show (numT : ℝ) < (det : ℝ) by nlinarith)
    rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true h3, decide_eq_true h4] at h
    cases h
  · have hdet_r : (det : ℝ) < 0 := by exact_mod_cast hneg
    have h1 : det < numS := by exact_mod_cast (show (det : ℝ) < (numS : ℝ) by nlinarith)
    have h2 : numS < 0 := by exact_mod_cast (show (numS : ℝ) < 0 by nlinarith)
    have h3 : det < numT := by exact_mod_cast (show (det : ℝ) < (numT : ℝ) by nlinarith)
    have h4 : numT < 0 := by exact_mod_cast (show (numT : ℝ) < 0 by nlinarith)
    rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true h3, decide_eq_true h4] at h
    cases h
  · have hdet0 : det = 0 := by omega
    have hnumS0 : numS = 0 := by
      exact_mod_cast (show (numS : ℝ) = 0 by rw [← hs_det, hdet0, Int.cast_zero, mul_zero])
    have hnumT0 : numT = 0 := by
      exact_mod_cast (show (numT : ℝ) = 0 by rw [← ht_det, hdet0, Int.cast_zero, mul_zero])
    rw [hnumS0, hnumT0, bne_self_eq_false, Bool.false_or, Bool.false_or] at h
    have h1 := (Bool.and_eq_true _ _).mp h
    have hlen_r : (0 : ℝ) < (len2 : ℝ) := by exact_mod_cast of_decide_eq_true h1.1
    rcases Bool.or_eq_true_iff.mp h1.2 with hle0 | hge
    · obtain ⟨hc, hd⟩ := (Bool.and_eq_true _ _).mp hle0
      have hc_r : (projC : ℝ) ≤ 0 := by exact_mod_cast of_decide_eq_true hc
      have hd_r : (projD : ℝ) ≤ 0 := by exact_mod_cast of_decide_eq_true hd
      nlinarith
    · obtain ⟨hc, hd⟩ := (Bool.and_eq_true _ _).mp hge
      have hc_r : (len2 : ℝ) ≤ (projC : ℝ) := by exact_mod_cast of_decide_eq_true hc
      have hd_r : (len2 : ℝ) ≤ (projD : ℝ) := by exact_mod_cast of_decide_eq_true hd
      nlinarith

private lemma mem_segment_Ioo_symm {z₁ z₂ z : ℂ}
    (hz : z ∈ _root_.Path.segment z₂ z₁ '' Ioo (0 : unitInterval) 1) :
    z ∈ _root_.Path.segment z₁ z₂ '' Ioo (0 : unitInterval) 1 := by
  obtain ⟨t, ht, rfl⟩ := hz
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  let s : unitInterval := ⟨1 - (t : ℝ), ⟨by linarith, by linarith⟩⟩
  refine ⟨s, ⟨Subtype.mk_lt_mk.mpr (by linarith), Subtype.mk_lt_mk.mpr (by linarith)⟩, ?_⟩
  rw [_root_.Path.segment_apply, _root_.Path.segment_apply, AffineMap.lineMap_apply_module,
    AffineMap.lineMap_apply_module]
  change (1 - (1 - (t : ℝ))) • z₁ + (1 - (t : ℝ)) • z₂ = _
  rw [sub_sub_cancel, add_comm]

private lemma segment_Ioo_symm (z₁ z₂ : ℂ) :
    _root_.Path.segment z₂ z₁ '' Ioo (0 : unitInterval) 1 =
      _root_.Path.segment z₁ z₂ '' Ioo (0 : unitInterval) 1 := by
  ext z
  exact ⟨mem_segment_Ioo_symm, mem_segment_Ioo_symm⟩

private lemma icosahedronEdges_length : icosahedronEdges.length = 30 := by decide

private def icoEdgeNat (k : ℕ) : Fin 12 × Fin 12 :=
  icosahedronEdges.getD k (0, 0)

private lemma icoEdgeNat_eq_getElem {k : ℕ} (hk : k < icosahedronEdges.length) :
    icoEdgeNat k = icosahedronEdges[k] := by
  simp [icoEdgeNat, List.getD_eq_getElem?_getD, hk]

private lemma edge_mem_icosahedronEdges_of_adj {u v : Fin 12}
    (h : icosahedronAdjBool u v = true) :
    ∃ k : ℕ, k < 30 ∧
      (((icoEdgeNat k).1 = u ∧ (icoEdgeNat k).2 = v) ∨
      ((icoEdgeNat k).1 = v ∧ (icoEdgeNat k).2 = u)) := by
  unfold icosahedronAdjBool at h
  rw [List.any_eq_true] at h
  obtain ⟨p, hp_mem, hp_eq⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp_mem
  have hk30 : k < 30 := hk.trans_eq icosahedronEdges_length
  refine ⟨k, hk30, ?_⟩
  rw [icoEdgeNat_eq_getElem hk]
  rcases Bool.or_eq_true_iff.mp hp_eq with h1 | h1 <;>
    obtain ⟨h1a, h1b⟩ := (Bool.and_eq_true _ _).mp h1
  · exact Or.inl ⟨beq_iff_eq.mp h1a, beq_iff_eq.mp h1b⟩
  · exact Or.inr ⟨beq_iff_eq.mp h1a, beq_iff_eq.mp h1b⟩

private lemma icosahedron_avoid_lo :
    ∀ (i : Fin 15) (w : Fin 12),
      avoidOpenSeg (icosahedronIntCoord (icoEdgeNat i.val).1)
        (icosahedronIntCoord (icoEdgeNat i.val).2)
        (icosahedronIntCoord w) = true := by decide

private lemma icosahedron_avoid_hi :
    ∀ (i : Fin 15) (w : Fin 12),
      avoidOpenSeg (icosahedronIntCoord (icoEdgeNat (i.val + 15)).1)
        (icosahedronIntCoord (icoEdgeNat (i.val + 15)).2)
        (icosahedronIntCoord w) = true := by decide

private lemma icosahedron_avoid_edge {k : ℕ} (hk : k < 30) (w : Fin 12) :
    avoidOpenSeg (icosahedronIntCoord (icoEdgeNat k).1)
      (icosahedronIntCoord (icoEdgeNat k).2) (icosahedronIntCoord w) = true := by
  by_cases h15 : k < 15
  · exact icosahedron_avoid_lo ⟨k, h15⟩ w
  · have h := icosahedron_avoid_hi ⟨k - 15, by omega⟩ w
    simpa only [show k - 15 + 15 = k from by omega] using h

private lemma icosahedron_no_cross_b0 :
    ∀ (a : Fin 6) (j : Fin 30), a.val ≠ j.val →
      noOpenCross (icosahedronIntCoord (icoEdgeNat a.val).1)
        (icosahedronIntCoord (icoEdgeNat a.val).2)
        (icosahedronIntCoord (icoEdgeNat j.val).1)
        (icosahedronIntCoord (icoEdgeNat j.val).2) = true := by decide

private lemma icosahedron_no_cross_b1 :
    ∀ (a : Fin 6) (j : Fin 30), a.val + 6 ≠ j.val →
      noOpenCross (icosahedronIntCoord (icoEdgeNat (a.val + 6)).1)
        (icosahedronIntCoord (icoEdgeNat (a.val + 6)).2)
        (icosahedronIntCoord (icoEdgeNat j.val).1)
        (icosahedronIntCoord (icoEdgeNat j.val).2) = true := by decide

private lemma icosahedron_no_cross_b2 :
    ∀ (a : Fin 6) (j : Fin 30), a.val + 12 ≠ j.val →
      noOpenCross (icosahedronIntCoord (icoEdgeNat (a.val + 12)).1)
        (icosahedronIntCoord (icoEdgeNat (a.val + 12)).2)
        (icosahedronIntCoord (icoEdgeNat j.val).1)
        (icosahedronIntCoord (icoEdgeNat j.val).2) = true := by decide

private lemma icosahedron_no_cross_b3 :
    ∀ (a : Fin 6) (j : Fin 30), a.val + 18 ≠ j.val →
      noOpenCross (icosahedronIntCoord (icoEdgeNat (a.val + 18)).1)
        (icosahedronIntCoord (icoEdgeNat (a.val + 18)).2)
        (icosahedronIntCoord (icoEdgeNat j.val).1)
        (icosahedronIntCoord (icoEdgeNat j.val).2) = true := by decide

private lemma icosahedron_no_cross_b4 :
    ∀ (a : Fin 6) (j : Fin 30), a.val + 24 ≠ j.val →
      noOpenCross (icosahedronIntCoord (icoEdgeNat (a.val + 24)).1)
        (icosahedronIntCoord (icoEdgeNat (a.val + 24)).2)
        (icosahedronIntCoord (icoEdgeNat j.val).1)
        (icosahedronIntCoord (icoEdgeNat j.val).2) = true := by decide

private lemma icosahedron_no_cross_edge {i j : ℕ} (hi : i < 30) (hj : j < 30) (hij : i ≠ j) :
    noOpenCross (icosahedronIntCoord (icoEdgeNat i).1)
      (icosahedronIntCoord (icoEdgeNat i).2)
      (icosahedronIntCoord (icoEdgeNat j).1)
      (icosahedronIntCoord (icoEdgeNat j).2) = true := by
  by_cases h6 : i < 6
  · exact icosahedron_no_cross_b0 ⟨i, h6⟩ ⟨j, hj⟩ hij
  · by_cases h12 : i < 12
    · have h := icosahedron_no_cross_b1 ⟨i - 6, by omega⟩ ⟨j, hj⟩ (by dsimp; omega)
      simpa only [show i - 6 + 6 = i from by omega] using h
    · by_cases h18 : i < 18
      · have h := icosahedron_no_cross_b2 ⟨i - 12, by omega⟩ ⟨j, hj⟩ (by dsimp; omega)
        simpa only [show i - 12 + 12 = i from by omega] using h
      · by_cases h24 : i < 24
        · have h := icosahedron_no_cross_b3 ⟨i - 18, by omega⟩ ⟨j, hj⟩ (by dsimp; omega)
          simpa only [show i - 18 + 18 = i from by omega] using h
        · have h := icosahedron_no_cross_b4 ⟨i - 24, by omega⟩ ⟨j, hj⟩ (by dsimp; omega)
          simpa only [show i - 24 + 24 = i from by omega] using h

/-- Explicit straight-line planar drawing of `icosahedronGraph` in `ℂ` (`figure-s15`). -/
theorem isPlanarDrawing_icosahedronGraph :
    icosahedronGraph.IsPlanarDrawing icosahedronVertex
      (fun u v _ ↦ _root_.Path.segment (icosahedronVertex u) (icosahedronVertex v)) := by
  refine isPlanarDrawing_iff.mpr
    ⟨injective_icosahedronVertex,
      fun u v h ↦ _root_.Path.segment_injective_of_ne (injective_icosahedronVertex.ne h.ne),
      ?_, ?_, ?_⟩
  · intro u v _; rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
  · intro u v h w
    obtain ⟨k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := edge_mem_icosahedronEdges_of_adj h
    · exact notMem_segment_Ioo_of_avoidOpenSeg (icosahedron_avoid_edge hk w)
    · rw [segment_Ioo_symm]
      exact notMem_segment_Ioo_of_avoidOpenSeg (icosahedron_avoid_edge hk w)
  · intro u v u' v' h h' hne
    obtain ⟨i, hi, hi_eq⟩ := edge_mem_icosahedronEdges_of_adj h
    obtain ⟨j, hj, hj_eq⟩ := edge_mem_icosahedronEdges_of_adj h'
    have hij : i ≠ j := by
      rintro rfl
      rcases hi_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj_eq with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hne (by rw [← h1, ← h2, ← h3, ← h4])
      · exact hne (by rw [← h1, ← h2, ← h3, ← h4, Sym2.eq_swap])
      · exact hne (by rw [← h1, ← h2, ← h3, ← h4, Sym2.eq_swap])
      · exact hne (by rw [← h1, ← h2, ← h3, ← h4])
    have hdisj := disjoint_segment_Ioo_of_noOpenCross (icosahedron_no_cross_edge hi hj hij)
    rw [← icosahedronVertex_eq_intCoord, ← icosahedronVertex_eq_intCoord,
      ← icosahedronVertex_eq_intCoord, ← icosahedronVertex_eq_intCoord] at hdisj
    rcases hi_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hj_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hdisj
    · rwa [segment_Ioo_symm (icosahedronVertex (icoEdgeNat j).1)
        (icosahedronVertex (icoEdgeNat j).2)]
    · rwa [segment_Ioo_symm (icosahedronVertex (icoEdgeNat i).1)
        (icosahedronVertex (icoEdgeNat i).2)]
    · rw [segment_Ioo_symm (icosahedronVertex (icoEdgeNat i).1)
          (icosahedronVertex (icoEdgeNat i).2),
        segment_Ioo_symm (icosahedronVertex (icoEdgeNat j).1)
          (icosahedronVertex (icoEdgeNat j).2)]
      exact hdisj

/-- The 12-vertex 5-regular icosahedron graph (`figure-s15`) is topologically planar. -/
theorem isTopologicallyPlanar_icosahedronGraph : icosahedronGraph.IsTopologicallyPlanar :=
  isPlanarDrawing_icosahedronGraph.isTopologicallyPlanar

/-- Because `W_{h,5}` has a vertex `v₃` of degree `6` while `icosahedronGraph` is `5`-regular,
`icosahedronGraph` is `W_{h,5}`-free for every `h : ℕ`. -/
theorem free_icosahedronGraph_quasiDoubleStar (h : ℕ) :
    (quasiDoubleStar h 5).Free icosahedronGraph := by
  intro ⟨f⟩
  have hle := le_degree_of_copy f (qdsV3 h 5)
  rw [degree_qdsV3, degree_icosahedronGraph] at hle; omega

/-- Integer lower bound `5 * (n / 2) ≤ ex_P(n, W_{h,5})` from `n / 12` disjoint copies of
`icosahedronGraph` when `12 ∣ n` (Section 3, line 250). -/
theorem five_mul_div_two_le_planarExtremalNumber_of_twelve_dvd {h n : ℕ} (hdvd : 12 ∣ n) :
    5 * (n / 2) ≤ planarExtremalNumber n (quasiDoubleStar h 5) := by
  set r := n / 12
  have hcard : Nat.card (Fin r × Fin 12) = n := by
    rw [natCard_finReplicate, Nat.card_fin]; exact Nat.div_mul_cancel hdvd
  have hpl : (finReplicateGraph r icosahedronGraph).IsTopologicallyPlanar :=
    isTopologicallyPlanar_finReplicateGraph_of_segment r
      isPlanarDrawing_icosahedronGraph abs_icosahedronVertex_re_le
  have hfree : (quasiDoubleStar h 5).Free (finReplicateGraph r icosahedronGraph) :=
    free_finReplicateGraph_of_connected (connected_quasiDoubleStar h 5) r
      (free_icosahedronGraph_quasiDoubleStar h)
  refine le_planarExtremalNumber_of_exists hcard hpl hfree ?_
  rw [ncard_edgeSet_finReplicateGraph, ncard_edgeSet_icosahedronGraph]
  obtain ⟨q, rfl⟩ := hdvd; omega

/-- Real-valued planar Turán lower bound `(5 / 2) * n ≤ ex_P(n, W_{h,5})` when `12 ∣ n`
(Section 3, lines 249–250, Theorem `thm-h+k=6` (2)–(3)). -/
theorem five_div_two_mul_le_planarExtremalNumber_of_twelve_dvd {h n : ℕ} (hdvd : 12 ∣ n) :
    (5 / 2 : ℝ) * (n : ℝ) ≤ (planarExtremalNumber n (quasiDoubleStar h 5) : ℝ) := by
  have hcast : ((5 * (n / 2) : ℕ) : ℝ) ≤ (planarExtremalNumber n (quasiDoubleStar h 5) : ℝ) := by
    exact_mod_cast five_mul_div_two_le_planarExtremalNumber_of_twelve_dvd (h := h) hdvd
  obtain ⟨q, rfl⟩ := hdvd
  rw [(by omega : 12 * q / 2 = 6 * q)] at hcast
  have lhs_eq : (5 / 2 : ℝ) * ((12 * q : ℕ) : ℝ) = ((5 * (6 * q) : ℕ) : ℝ) := by
    push_cast; ring
  rwa [lhs_eq]

end Icosahedron

end Papers.arxiv_2507_11860

end
