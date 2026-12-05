module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanja Dravec, Vesna Iršič Chenoweth, Andrej
   Taranenko, "The radius capture number", arXiv:2502.10136, https://arxiv.org/abs/2502.10136.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10136.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Girth

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth

/-!
# Radius Capture Number: Radius Upper Bound, Girth Lower Bound, and Cycle Sharpness

Formalizes the radius upper bound, girth lower bound, sufficient condition for attaining
`rc(G) = rad(G) - 1`, and exact radius capture numbers for cycle graphs from Section 3
(`\label{sec:bounds}`, excluding `\label{thm:poly}`) of Tanja Dravec, Vesna Iršič Chenoweth,
and Andrej Taranenko, *The radius capture number* (`arXiv:2502.10136`), verified under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2502_10136.isRadiusCaptureWin_radius_sub_one` and
  `radiusCaptureNumber_le_radius_sub_one`: Theorem establishing $\mathrm{rc}(G) \le
  \mathrm{rad}(G) - 1$ for every
  connected graph `G`.
* `Papers.arxiv_2502_10136.radius_cycleGraph`,
  `Papers.arxiv_2502_10136.radiusCaptureNumber_cycleGraph_two_mul`, and
  `Papers.arxiv_2502_10136.radiusCaptureNumber_cycleGraph_two_mul_eq_radius_sub_one`: sharpness
  of `\label{thm:boundRad}` on even cycle graphs $C_{2m}$.
* `Papers.arxiv_2502_10136.radiusCaptureNumber_eq_radius_sub_one_of_isStepOrStay`: sufficient
  distance-preservation condition ensuring $\mathrm{rc}(G) = \mathrm{rad}(G) - 1$.
* `girth_div_two_sub_one_le_radiusCaptureNumber`: Theorem proving $\lfloor g(G) / 2 \rfloor - 1
  \le \mathrm{rc}(G)$ for every
  connected graph `G`.
* `Papers.arxiv_2502_10136.girth_cycleGraph`,
  `Papers.arxiv_2502_10136.radiusCaptureNumber_cycleGraph`,
  `Papers.arxiv_2502_10136.radiusCaptureNumber_cycleGraph_eq_girth_div_two_sub_one`, and
  `Papers.arxiv_2502_10136.radiusCaptureNumber_cycleGraph_eq_radius_sub_one`: exact radius
  capture numbers of cycle graphs $C_n$ showing sharpness of `\label{thm:BoundGirth}` for all
  $n \ge 4$.

## Source correspondence

* Section 3 (Bounds and complexity, `main.tex`,
  lines 123–165, excluding `\label{thm:poly}`):
  * Theorem (`\label{thm:boundRad}`, lines 127–133): `isRadiusCaptureWin_radius_sub_one`,
    `radiusCaptureNumber_le_radius_sub_one`.
  * Even-cycle sharpness remark (line 135): `radius_cycleGraph`,
    `radiusCaptureNumber_cycleGraph_two_mul`,
    `radiusCaptureNumber_cycleGraph_two_mul_eq_radius_sub_one`.
  * Sufficient condition for `rc(G) = rad(G) - 1` (line 137):
    `radiusCaptureNumber_eq_radius_sub_one_of_isStepOrStay`.
  * Theorem (`\label{thm:BoundGirth}`, lines 154–162):
    `girth_div_two_sub_one_le_radiusCaptureNumber`.
  * Cycle sharpness remark (line 164): `girth_cycleGraph`, `radiusCaptureNumber_cycleGraph`,
    `radiusCaptureNumber_cycleGraph_eq_girth_div_two_sub_one`,
    `radiusCaptureNumber_cycleGraph_eq_radius_sub_one`.

## Formalization Notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2502_10136

/-! ### 1. Radius Upper Bound and Sufficient Equality Condition -/

section RadiusBound

/-- **Theorem, win-predicate form**: if `G` is connected and has finite
radius `G.radius ≠ ⊤`, then `G ∈ \mathcal{CWRC}(rad(G) - 1)`. -/
theorem isRadiusCaptureWin_radius_sub_one {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (hrad : G.radius ≠ ⊤) : IsRadiusCaptureWin G (G.radius.toNat - 1) := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v, hv⟩ := G.exists_eccent_eq_radius
  rw [isRadiusCaptureWin_iff]
  refine ⟨v, fun r₁ ↦ ?_⟩
  have hle : (G.dist v r₁ : ℕ∞) ≤ G.radius := by
    rw [(hG v r₁).coe_dist_eq_edist, ← hv]
    exact G.edist_le_eccent
  have hdist_le : G.dist v r₁ ≤ G.radius.toNat := by
    rw [← ENat.natCast_toNat hrad, Nat.cast_le] at hle
    exact hle
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v r₁
  cases p with
  | nil =>
    exact .caught (by simp)
  | @cons _ v' _ hadj q =>
    refine .copWin (IsStepOrStay.of_adj hadj) ?_
    have hq : q.length ≤ G.radius.toNat - 1 := by
      rw [Walk.length_cons] at hp
      omega
    exact (SimpleGraph.edist_le q).trans (Nat.cast_le.mpr hq)

/-- **Theorem**: for every connected graph `G`,
`radiusCaptureNumber G ≤ G.radius - 1`. -/
theorem radiusCaptureNumber_le_radius_sub_one {V : Type*} {G : SimpleGraph V} (hG : G.Connected) :
    radiusCaptureNumber G ≤ G.radius - 1 := by
  by_cases hrad : G.radius = ⊤
  · simp [hrad]
  · have hle := radiusCaptureNumber_le_of_isRadiusCaptureWin
      (isRadiusCaptureWin_radius_sub_one hG hrad)
    rwa [ENat.natCast_sub, ENat.natCast_toNat hrad, Nat.cast_one] at hle

/-- **Sufficient condition for `rc(G) = rad(G) - 1`**: if `G` is connected with finite radius and
for every pair `(x, y)` at distance `G.radius` and every step-or-stay move `x → x'` there exists
a step-or-stay response `y → y'` maintaining distance `G.radius`, then
`radiusCaptureNumber G = G.radius - 1`. -/
theorem radiusCaptureNumber_eq_radius_sub_one_of_isStepOrStay {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (hrad : G.radius ≠ ⊤)
    (hstep : ∀ x y : V, G.edist x y = G.radius → ∀ x' : V, G.IsStepOrStay x x' →
      ∃ y' : V, G.IsStepOrStay y y' ∧ G.edist x' y' = G.radius) :
    radiusCaptureNumber G = G.radius - 1 := by
  have : Nonempty V := hG.nonempty
  refine le_antisymm (radiusCaptureNumber_le_radius_sub_one hG) ?_
  by_cases hzero : G.radius = 0
  · simp [hzero]
  · set R : ℕ := G.radius.toNat
    have hR_coe : (R : ℕ∞) = G.radius := ENat.natCast_toNat hrad
    have hR_pos : 1 ≤ R := by
      have hz : R ≠ 0 := fun h ↦ hzero (by rw [← hR_coe, h, Nat.cast_zero])
      omega
    rw [← hR_coe, ← Nat.cast_one, ← ENat.natCast_sub]
    refine le_radiusCaptureNumber_of_not_win fun hk ↦ ?_
    have hR2 : 2 ≤ R := by omega
    refine not_isRadiusCaptureWin_of_invariant (fun c r ↦ G.edist c r = G.radius) ?_ ?_ ?_
    · intro c₁
      have hlt : ((R - 1 : ℕ) : ℕ∞) < G.eccent c₁ := by
        calc
          ((R - 1 : ℕ) : ℕ∞) < (R : ℕ∞) := Nat.cast_lt.mpr (by omega)
          _ = G.radius := hR_coe
          _ ≤ G.eccent c₁ := G.radius_le_eccent
      rw [eccent, lt_iSup_iff] at hlt
      obtain ⟨z, hz⟩ := hlt
      rw [← (hG c₁ z).coe_dist_eq_edist, Nat.cast_lt] at hz
      obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist c₁ z
      refine ⟨p.getVert R, ?_⟩
      have hsub : (p.take R).IsSubwalk p := p.isSubwalk_take R
      have hdist_take := SimpleGraph.length_eq_dist_of_subwalk hp hsub
      have hlen_take : (p.take R).length = R := by
        rw [Walk.take_length]
        omega
      rw [← (hG c₁ (p.getVert R)).coe_dist_eq_edist, ← hdist_take, hlen_take, hR_coe]
    · intro c r hcr hd
      rw [hcr, ← hR_coe, Nat.cast_le] at hd
      omega
    · intro c r c' hcr hc'
      have hc'dist : G.edist c c' ≤ 1 := by
        rw [edist_le_one_iff_adj_or_eq]
        rcases hc' with rfl | hadj
        · exact Or.inr rfl
        · exact Or.inl hadj
      refine ⟨fun hd ↦ ?_, hstep c r hcr c' hc'⟩
      have hbound : (R : ℕ∞) ≤ 1 + ((R - 1 - 1 : ℕ) : ℕ∞) := by
        calc
          (R : ℕ∞) = G.radius := hR_coe
          _ = G.edist c r := hcr.symm
          _ ≤ G.edist c c' + G.edist c' r := G.edist_triangle
          _ ≤ 1 + ((R - 1 - 1 : ℕ) : ℕ∞) := add_le_add hc'dist hd
      rw [← Nat.cast_one, ← Nat.cast_add, Nat.cast_le] at hbound
      omega

end RadiusBound

/-! ### 2. Girth Lower Bound -/

section GirthBound

/-- If `p : G.Walk c r` is a shortest walk and `G.Adj r r'`, then any vertex `r' ∈ p.support`
must equal `p.penultimate`. -/
private lemma notMem_support_of_length_eq_dist_of_adj {V : Type*} {G : SimpleGraph V}
    {c r r' : V} {p : G.Walk c r} (hp : p.length = G.dist c r) (hadj : G.Adj r r')
    (hne : r' ≠ p.penultimate) : r' ∉ p.support := by
  classical
  intro hmem
  have hsub : (p.dropUntil r' hmem).IsSubwalk p := p.isSubwalk_dropUntil hmem
  have hlen_drop : (p.dropUntil r' hmem).length = 1 := by
    rw [SimpleGraph.length_eq_dist_of_subwalk hp hsub, dist_eq_one_iff_adj.mpr hadj.symm]
  have hspec := p.take_spec hmem
  have hp_len : p.length = (p.takeUntil r' hmem).length + 1 := by
    have hlen := congrArg Walk.length hspec.symm
    rwa [Walk.length_append, hlen_drop] at hlen
  have hpen : p.penultimate = r' := by
    change p.getVert (p.length - 1) = r'
    rw [hp_len, Nat.add_sub_cancel]
    have hgv := congrArg (fun w : G.Walk c r ↦ w.getVert (p.takeUntil r' hmem).length) hspec.symm
    rw [Walk.getVert_append] at hgv
    simpa using hgv
  exact hne hpen.symm

/-- On a shortest cycle `w` of `G` (with `G.girth = w.length`), if `r ∈ w.support` has
`G.dist c r = d` with `2 * d + 1 < w.length`, then at least one neighbor `r'` of `r` on `w` has
`d < G.dist c r'`. -/
private lemma exists_adj_mem_support_lt_dist_of_isCycle {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {v₀ : V} {w : G.Walk v₀ v₀} (hw : w.IsCycle) (hg : G.girth = w.length)
    {c r : V} (hr : r ∈ w.support) {d : ℕ} (hd2 : 2 * d + 1 < w.length)
    (hdist : G.dist c r = d) :
    ∃ r' ∈ w.support, G.Adj r r' ∧ d < G.dist c r' := by
  classical
  let w' : G.Walk r r := w.rotate r hr
  have hw' : w'.IsCycle := (Walk.isCycle_rotate hr).mpr hw
  have hne_nb : w'.snd ≠ w'.penultimate := hw'.snd_ne_penultimate
  obtain ⟨p, hp_path, hp_len⟩ := hG.exists_path_of_dist c r
  rw [hdist] at hp_len
  let r' : V := if w'.snd = p.penultimate then w'.penultimate else w'.snd
  have hr'_mem_w' : r' ∈ w'.support := by
    dsimp [r']
    split_ifs
    · exact Walk.getVert_mem_support w' (w'.length - 1)
    · exact Walk.getVert_mem_support w' 1
  have hr'_mem : r' ∈ w.support := (Walk.mem_support_rotate_iff w r hr).mp hr'_mem_w'
  have hr'_adj : G.Adj r r' := by
    dsimp [r']
    split_ifs
    · exact (Walk.adj_penultimate hw'.not_nil).symm
    · exact Walk.adj_snd hw'.not_nil
  have hr'_ne : r' ≠ p.penultimate := by
    dsimp [r']
    split_ifs with h
    · exact h ▸ hne_nb.symm
    · exact h
  refine ⟨r', hr'_mem, hr'_adj, ?_⟩
  by_contra! hle
  have hr'_notMem : r' ∉ p.support :=
    notMem_support_of_length_eq_dist_of_adj (hp_len.trans hdist.symm) hr'_adj hr'_ne
  let p₁ : G.Walk c r' := p.concat hr'_adj
  have hp₁_path : p₁.IsPath := hp_path.concat hr'_notMem hr'_adj
  have hp₁_len : p₁.length = d + 1 := by
    rw [Walk.length_concat, hp_len]
  obtain ⟨q, hq_path, hq_len⟩ := hG.exists_path_of_dist c r'
  have hp₁_ne_q : p₁ ≠ q := by
    intro heq
    have := congrArg Walk.length heq
    omega
  obtain ⟨_, _, _, cyc, hcyc, hcyc_len⟩ :=
    hp₁_path.exists_isCycle_length_le_add_of_ne hq_path hp₁_ne_q
  have hg_le : G.girth ≤ cyc.length := hcyc.girth_le_length
  omega

/-- **Theorem**: for every connected graph `G`,
`((G.girth / 2 - 1 : ℕ) : ℕ∞) ≤ radiusCaptureNumber G`. -/
theorem girth_div_two_sub_one_le_radiusCaptureNumber {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) : ((G.girth / 2 - 1 : ℕ) : ℕ∞) ≤ radiusCaptureNumber G := by
  by_cases hg4 : 4 ≤ G.girth
  · classical
    have hnot_acyc : ¬ G.IsAcyclic := girth_eq_zero.not.mp (by omega)
    obtain ⟨v₀, w, hw, hg_len⟩ := exists_girth_eq_length.mpr hnot_acyc
    set M : ℕ := G.girth / 2
    have hM2 : 2 ≤ M := by omega
    have hsucc : M - 2 + 1 = M - 1 := by omega
    rw [← hsucc]
    refine succ_le_radiusCaptureNumber_iff.mpr ?_
    refine not_isRadiusCaptureWin_of_invariant
      (fun c r ↦ r ∈ w.support ∧ M ≤ G.dist c r) ?_ ?_ ?_
    · intro c₁
      let s : Finset V := w.support.toFinset
      have hs : s.Nonempty := ⟨v₀, List.mem_toFinset.mpr w.start_mem_support⟩
      obtain ⟨r₁, hr₁s, hr₁max⟩ := Finset.exists_max_image s (G.dist c₁) hs
      have hr₁ : r₁ ∈ w.support := List.mem_toFinset.mp hr₁s
      refine ⟨r₁, hr₁, ?_⟩
      by_contra! hlt
      have hd2 : 2 * G.dist c₁ r₁ + 1 < w.length := by omega
      obtain ⟨r', hr'w, -, hr'gt⟩ :=
        exists_adj_mem_support_lt_dist_of_isCycle hG hw hg_len hr₁ hd2 rfl
      have hr's : r' ∈ s := List.mem_toFinset.mpr hr'w
      have := hr₁max r' hr's
      omega
    · intro c r ⟨_, hM⟩ hd
      rw [← (hG c r).coe_dist_eq_edist, Nat.cast_le] at hd
      omega
    · intro c r c' ⟨hrw, hM⟩ hc'
      have hc'dist : G.dist c c' ≤ 1 := by
        rcases hc' with rfl | hadj
        · simp
        · rw [dist_eq_one_iff_adj.mpr hadj]
      have htri : G.dist c r ≤ G.dist c c' + G.dist c' r := hG.dist_triangle
      have hM1 : M - 1 ≤ G.dist c' r := by omega
      refine ⟨fun hd ↦ ?_, ?_⟩
      · rw [← (hG c' r).coe_dist_eq_edist, Nat.cast_le] at hd
        omega
      · by_cases hstay : M ≤ G.dist c' r
        · exact ⟨r, G.isStepOrStay_refl r, hrw, hstay⟩
        · have hdeq : G.dist c' r = M - 1 := by omega
          have hd2 : 2 * (M - 1) + 1 < w.length := by omega
          obtain ⟨r', hr'w, hr'adj, hr'gt⟩ :=
            exists_adj_mem_support_lt_dist_of_isCycle hG hw hg_len hrw hd2 hdeq
          exact ⟨r', IsStepOrStay.of_adj hr'adj, hr'w, by omega⟩
  · have hz : G.girth / 2 - 1 = 0 := by omega
    rw [hz, Nat.cast_zero]
    exact zero_le

end GirthBound

/-! ### 3. Sharpness for Cycle Graphs (`main.tex`, lines 135 and 164) -/

section CycleSharpness

private lemma fin_val_neg_of_ne_zero {m : ℕ} {x : Fin (m + 2)} (hx : x ≠ 0) :
    (-x).val = m + 2 - x.val := by
  rw [Fin.val_neg]
  split_ifs with h
  · exact absurd h hx
  · rfl

private def cycRingMin {m : ℕ} (x : Fin (m + 2)) : ℕ :=
  min x.val (-x).val

private lemma cycRingMin_neg {m : ℕ} (x : Fin (m + 2)) :
    cycRingMin (-x) = cycRingMin x := by
  simp [cycRingMin, min_comm]

private lemma cycRingMin_add_one_le {m : ℕ} (x : Fin (m + 2)) :
    cycRingMin (x + 1) ≤ cycRingMin x + 1 := by
  have hm : 1 < m + 2 := by omega
  have h1 : (1 : Fin (m + 2)).val = 1 := Nat.mod_eq_of_lt hm
  by_cases hx0 : x.val = 0
  · have hx : x = 0 := Fin.ext hx0
    subst hx
    simp only [cycRingMin, zero_add, neg_zero, Fin.val_zero, min_self, h1]
    exact min_le_left _ _
  · by_cases hxm : x.val + 1 = m + 2
    · have hx1 : x + 1 = 0 := Fin.ext (by
        change (x.val + (1 : Fin (m + 2)).val) % (m + 2) = (0 : Fin (m + 2)).val
        rw [h1, hxm, Nat.mod_self, Fin.val_zero])
      simp [cycRingMin, hx1]
    · have hlt : x.val + 1 < m + 2 := by omega
      have ha : (x + 1).val = x.val + 1 := by
        rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlt]
      have hx_ne : x ≠ 0 := fun h ↦ hx0 (congrArg Fin.val h)
      have hx1_ne : x + 1 ≠ 0 := by
        intro h
        have hv := congrArg Fin.val h
        rw [ha, Fin.val_zero] at hv
        omega
      have hn1 : (-x).val = m + 2 - x.val := fin_val_neg_of_ne_zero hx_ne
      have hn2 : (-(x + 1)).val = m + 2 - (x.val + 1) := by
        rw [fin_val_neg_of_ne_zero hx1_ne, ha]
      simp only [cycRingMin, ha, hn1, hn2]
      omega

private lemma cycRingMin_sub_le_of_adj {m : ℕ} {a b : Fin (m + 2)}
    (hadj : (cycleGraph (m + 2)).Adj a b) (z : Fin (m + 2)) :
    cycRingMin (z - a) ≤ cycRingMin (z - b) + 1 := by
  rw [cycleGraph_adj] at hadj
  rcases hadj with h | h
  · have hzb : -(z - a) = -(z - b) + 1 := by
      calc
        -(z - a) = a - z := neg_sub z a
        _ = (a - b) + (b - z) := (sub_add_sub_cancel a b z).symm
        _ = (b - z) + (a - b) := add_comm _ _
        _ = -(z - b) + 1 := by rw [neg_sub z b, h]
    rw [← cycRingMin_neg (z - a), hzb, ← cycRingMin_neg (z - b)]
    exact cycRingMin_add_one_le _
  · have hza : z - a = (z - b) + 1 := by
      rw [← h, sub_add_sub_cancel]
    rw [hza]
    exact cycRingMin_add_one_le _

private lemma cycRingMin_le_walk_length {m : ℕ} {u v : Fin (m + 2)}
    (w : (cycleGraph (m + 2)).Walk u v) : cycRingMin (v - u) ≤ w.length := by
  induction w with
  | nil => simp [cycRingMin]
  | cons hadj _ ih =>
    simpa [Walk.length_cons] using (cycRingMin_sub_le_of_adj hadj _).trans (by omega)

private def finAddNat {m : ℕ} (u : Fin (m + 2)) (k : ℕ) : Fin (m + 2) :=
  ⟨(u.val + k) % (m + 2), Nat.mod_lt _ (by omega)⟩

private lemma finAddNat_zero {m : ℕ} (u : Fin (m + 2)) : finAddNat u 0 = u :=
  Fin.ext (by simp [finAddNat, Nat.mod_eq_of_lt u.isLt])

private lemma finAddNat_succ {m : ℕ} (u : Fin (m + 2)) (k : ℕ) :
    finAddNat u (k + 1) = finAddNat u k + 1 := by
  ext
  have h1 : (1 : Fin (m + 2)).val = 1 := by
    change 1 % (m + 2) = 1
    exact Nat.mod_eq_of_lt (by omega)
  simp only [finAddNat, Fin.val_add, h1]
  symm
  rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma edist_cycleGraph_finAddNat_le {m : ℕ} (u : Fin (m + 2)) (k : ℕ) :
    (cycleGraph (m + 2)).edist u (finAddNat u k) ≤ (k : ℕ∞) := by
  induction k with
  | zero => simp [finAddNat_zero]
  | succ k ih =>
    have hadj : (cycleGraph (m + 2)).Adj (finAddNat u k) (finAddNat u (k + 1)) := by
      rw [finAddNat_succ, cycleGraph_adj]
      right
      exact add_sub_cancel_left (finAddNat u k) 1
    calc
      (cycleGraph (m + 2)).edist u (finAddNat u (k + 1))
          ≤ (cycleGraph (m + 2)).edist u (finAddNat u k) +
            (cycleGraph (m + 2)).edist (finAddNat u k) (finAddNat u (k + 1)) :=
        SimpleGraph.edist_triangle
      _ ≤ (k : ℕ∞) + 1 := add_le_add ih (by
        simpa using SimpleGraph.edist_le (Walk.cons hadj .nil))
      _ = ((k + 1 : ℕ) : ℕ∞) := by norm_cast

private lemma connected_cycleGraph_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (cycleGraph n).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine Connected.mk (fun u v ↦ ?_)
  let k : ℕ := (v - u).val
  have hfin : finAddNat u k = v := by
    ext
    dsimp [finAddNat, k]
    rw [Fin.val_sub, Nat.add_mod_mod]
    rw [show u.val + (m + 2 - u.val + v.val) = (m + 2) + v.val by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt v.isLt]
  have hed : (cycleGraph (m + 2)).edist u v ≠ ⊤ := by
    have hle := edist_cycleGraph_finAddNat_le u k
    rw [hfin] at hle
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle
  obtain ⟨w, _⟩ := SimpleGraph.exists_walk_of_edist_ne_top hed
  exact ⟨w⟩

/-- For `2 ≤ n`, shifting `u : Fin n` by `n / 2` gives a vertex at distance at least `n / 2` in
`cycleGraph n`. -/
theorem half_le_edist_cycleGraph_add_half {n : ℕ} (hn : 2 ≤ n) (u : Fin n) :
    ((n / 2 : ℕ) : ℕ∞) ≤
      (cycleGraph n).edist u ⟨(u.val + n / 2) % n, Nat.mod_lt _ (by omega)⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  set h : ℕ := (m + 2) / 2
  have hh : h < m + 2 := by omega
  let v : Fin (m + 2) := u + ⟨h, hh⟩
  have hv_eq : (⟨(u.val + (m + 2) / 2) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = v :=
    Fin.ext (by simp [v, h, Fin.val_add])
  rw [hv_eq]
  have hv_sub : v - u = ⟨h, hh⟩ := by simp [v]
  have hmin : cycRingMin (v - u) = h := by
    rw [hv_sub]
    have hne : (⟨h, hh⟩ : Fin (m + 2)) ≠ 0 := by
      intro h0
      have hv0 := congrArg Fin.val h0
      dsimp [h] at hv0
      omega
    have hn : (-⟨h, hh⟩ : Fin (m + 2)).val = m + 2 - h := fin_val_neg_of_ne_zero hne
    simp only [cycRingMin, hn]
    omega
  by_cases htop : (cycleGraph (m + 2)).edist u v = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
    rw [← hw, Nat.cast_le, ← hmin]
    exact cycRingMin_le_walk_length w

/-- For `1 ≤ n`, the radius of `cycleGraph n` equals `((n / 2 : ℕ) : ℕ∞)`. -/
theorem radius_cycleGraph {n : ℕ} (hn : 1 ≤ n) : (cycleGraph n).radius = ((n / 2 : ℕ) : ℕ∞) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hr : (cycleGraph 1).radius = 0 := by
      rw [← le_zero_iff]
      refine (SimpleGraph.radius_le_eccent (u := (0 : Fin 1))).trans ?_
      rw [SimpleGraph.eccent_le_iff]
      intro v
      rw [Subsingleton.elim v 0]
      simp
    simpa using hr
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    refine le_antisymm ?_ (le_iInf fun u ↦ ?_)
    · refine (SimpleGraph.radius_le_eccent (u := (0 : Fin (m + 2)))).trans ?_
      rw [SimpleGraph.eccent_le_iff]
      intro v
      have h1 : (cycleGraph (m + 2)).edist 0 v ≤ (v.val : ℕ∞) := by
        have hv := edist_cycleGraph_finAddNat_le (0 : Fin (m + 2)) v.val
        have hzero : finAddNat (0 : Fin (m + 2)) v.val = v := by
          ext; simp [finAddNat, Nat.mod_eq_of_lt v.isLt]
        rwa [hzero] at hv
      have h2 : (cycleGraph (m + 2)).edist 0 v ≤ ((-v).val : ℕ∞) := by
        have hv := edist_cycleGraph_finAddNat_le v (-v).val
        have hneg0 : finAddNat v (-v).val = 0 := by
          ext
          dsimp [finAddNat]
          by_cases hv0 : v = 0
          · subst hv0; simp
          · rw [fin_val_neg_of_ne_zero hv0, show v.val + (m + 2 - v.val) = m + 2 by omega,
              Nat.mod_self]
        rwa [hneg0, SimpleGraph.edist_comm] at hv
      have hmin : cycRingMin v ≤ (m + 2) / 2 := by
        by_cases hv0 : v = 0
        · simp [cycRingMin, hv0]
        · have hn : (-v).val = m + 2 - v.val := fin_val_neg_of_ne_zero hv0
          simp only [cycRingMin, hn]
          omega
      rcases le_total v.val (-v).val with hle | hle
      · exact h1.trans (Nat.cast_le.mpr (by simpa [cycRingMin, min_eq_left hle] using hmin))
      · exact h2.trans (Nat.cast_le.mpr (by simpa [cycRingMin, min_eq_right hle] using hmin))
    · exact (half_le_edist_cycleGraph_add_half (n := m + 2) (by omega) u).trans
        (SimpleGraph.edist_le_eccent (G := cycleGraph (m + 2)) (u := u))

/-- For `3 ≤ n`, the girth of `cycleGraph n` equals `n`. -/
theorem girth_cycleGraph {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).girth = n :=
  SimpleGraph.girth_cycleGraph_of_three_le hn

/-- For `4 ≤ n`, `radiusCaptureNumber (cycleGraph n) = ((n / 2 - 1 : ℕ) : ℕ∞)`. -/
theorem radiusCaptureNumber_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    radiusCaptureNumber (cycleGraph n) = ((n / 2 - 1 : ℕ) : ℕ∞) := by
  have hconn : (cycleGraph n).Connected := connected_cycleGraph_of_two_le (by omega)
  refine le_antisymm ?_ ?_
  · have hup := radiusCaptureNumber_le_radius_sub_one hconn
    rwa [radius_cycleGraph (by omega), ← Nat.cast_one, ← ENat.natCast_sub] at hup
  · have hlo := girth_div_two_sub_one_le_radiusCaptureNumber hconn
    rwa [girth_cycleGraph (by omega)] at hlo

/-- For `4 ≤ n`, `radiusCaptureNumber (cycleGraph n)` equals the girth lower bound
`(((cycleGraph n).girth / 2 - 1 : ℕ) : ℕ∞)`. -/
theorem radiusCaptureNumber_cycleGraph_eq_girth_div_two_sub_one {n : ℕ} (hn : 4 ≤ n) :
    radiusCaptureNumber (cycleGraph n) = (((cycleGraph n).girth / 2 - 1 : ℕ) : ℕ∞) := by
  rw [radiusCaptureNumber_cycleGraph hn, girth_cycleGraph (by omega)]

/-- For `1 ≤ n`, `radiusCaptureNumber (cycleGraph n)` equals `(cycleGraph n).radius - 1`. -/
theorem radiusCaptureNumber_cycleGraph_eq_radius_sub_one {n : ℕ} (hn : 1 ≤ n) :
    radiusCaptureNumber (cycleGraph n) = (cycleGraph n).radius - 1 := by
  rw [radius_cycleGraph hn, ← Nat.cast_one, ← ENat.natCast_sub]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simpa using radiusCaptureNumber_of_subsingleton (cycleGraph 1)
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with rfl | hn3
    · rw [cycleGraph_two_eq_top]
      simpa using (radiusCaptureNumber_top (V := Fin 2))
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn3) with rfl | hn4
      · rw [cycleGraph_three_eq_top]
        simpa using (radiusCaptureNumber_top (V := Fin 3))
      · exact radiusCaptureNumber_cycleGraph hn4

/-- Sharpness of `\label{thm:boundRad}` on even cycles: for `1 ≤ m`,
`radiusCaptureNumber (cycleGraph (2 * m)) = ((m - 1 : ℕ) : ℕ∞)`. -/
theorem radiusCaptureNumber_cycleGraph_two_mul {m : ℕ} (hm : 1 ≤ m) :
    radiusCaptureNumber (cycleGraph (2 * m)) = ((m - 1 : ℕ) : ℕ∞) := by
  have h := radiusCaptureNumber_cycleGraph_eq_radius_sub_one (n := 2 * m) (by omega)
  rwa [radius_cycleGraph (by omega), Nat.mul_div_right _ (by decide),
    ← Nat.cast_one, ← ENat.natCast_sub] at h

/-- Sharpness of `\label{thm:boundRad}` on even cycles in radius form: for `1 ≤ m`,
`radiusCaptureNumber (cycleGraph (2 * m)) = (cycleGraph (2 * m)).radius - 1`. -/
theorem radiusCaptureNumber_cycleGraph_two_mul_eq_radius_sub_one {m : ℕ} (hm : 1 ≤ m) :
    radiusCaptureNumber (cycleGraph (2 * m)) = (cycleGraph (2 * m)).radius - 1 :=
  radiusCaptureNumber_cycleGraph_eq_radius_sub_one (by omega)

end CycleSharpness

end Papers.arxiv_2502_10136
