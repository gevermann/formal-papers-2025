module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Petit, Geertrui Van de Voorde,
   "On certain blocking sets and the minimum weight of the code of generalised polygons",
   arXiv:2511.07697 (v1), https://arxiv.org/abs/2511.07697v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07697.Defs

/-!
# Levi-Graph Equivalences, Thickness, and Unique Closest Elements

Foundational equivalences and structural APIs for Section 1.2.1 and `support_weightedPointVec_eq`:

- `isWeakGeneralizedPolygon_iff_leviGraph`: for `3 ≤ n` under the
  standing conditions `∃ p₁ p₂ : P, p₁ ≠ p₂`, `∀ p : P, ∃ l₁ l₂ : L, p ∈ l₁ ∧ p ∈ l₂ ∧ l₁ ≠ l₂`,
  and `∀ l : L, ∃ p₁ p₂ : P, p₁ ∈ l ∧ p₂ ∈ l ∧ p₁ ≠ p₂`, `IsWeakGeneralizedPolygon P L n` holds
  iff `(leviGraph P L).ediam = n ∧ (leviGraph P L).egirth = (2 * n : ℕ)`.
- `hasOrdinaryPolygon_succ_iff_three_le`: on any weak generalised `n`-gon,
  `(GP3)` is equivalent to `(GP3')` (every point on `≥ 3` lines and every line on `≥ 3` points).
- `isThickGeneralizedPolygon_iff_isGeneralizedPolygon`: equivalence with upstream
  `Configuration.IsGeneralizedPolygon P L n`.
- `existsUnique_closest_point`: in any weak generalised `(2 * m)`-gon
  with `m ≥ 2`, every line `l` contains a unique point `w` minimizing `(leviGraph P L).edist` to
  `Sum.inl p`.
- `support_weightedPointVec_eq`: when none of `altGeomSum F s j` vanish for `0 ≤ j < m`,
  `Function.support (weightedPointVec F P L m s v) = pointBall P L (2 * m - 2) (Sum.inl v)`.

## Main declarations

- `Papers.arxiv_2511_07697.isWeakGeneralizedPolygon_iff_leviGraph`
- `Papers.arxiv_2511_07697.hasOrdinaryPolygon_succ_iff_three_le`
- `Papers.arxiv_2511_07697.isThickGeneralizedPolygon_iff_isGeneralizedPolygon`,
  `Papers.arxiv_2511_07697.IsThickGeneralizedPolygon.toIsGeneralizedPolygon`,
  `Papers.arxiv_2511_07697.IsThickGeneralizedPolygon.of_isGeneralizedPolygon`
- `Papers.arxiv_2511_07697.exists_edist_point_line_odd`
- `Papers.arxiv_2511_07697.existsUnique_point_edist_even_of_line`
- `Papers.arxiv_2511_07697.existsUnique_closest_point`
- `Papers.arxiv_2511_07697.support_weightedPointVec_eq`

## Source correspondence

- `main.tex` (`arXiv:2511.07697v1`):
  - Remark `\label{thickAlt}` (lines 101–107): `hasOrdinaryPolygon_succ_iff_three_le`.
  - Corollary `\label{incidenceGraph}` (lines 118–125): `isWeakGeneralizedPolygon_iff_leviGraph`.
  - Remark (line 109): `isThickGeneralizedPolygon_iff_isGeneralizedPolygon`.
  - Corollary `\label{uniqueClosest}` (lines 130–133): `existsUnique_closest_point`.
  - Remark (`\label{cxDef}`, lines 684–685): `support_weightedPointVec_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_07697

open Configuration

section CyclePolygonBridge

variable {P L : Type*} [Membership P L]

private lemma mod_succ_eq_self_add_one {k r : ℕ} (hr : r + 1 < k) : (r + 1) % k = r + 1 :=
  Nat.mod_eq_of_lt hr

private lemma mod_succ_eq_zero {k : ℕ} (hk : 0 < k) : ((k - 1) + 1) % k = 0 := by
  rw [Nat.sub_add_cancel hk, Nat.mod_self]

private lemma ordinaryPolygon_cycle_aux {k : ℕ} (hk : 2 ≤ k) (p : Fin k → P) (l : Fin k → L)
    (hp : Function.Injective p) (hl : Function.Injective l)
    (hinc : ∀ i : Fin k, p i ∈ l i ∧ p ⟨(i.val + 1) % k, Nat.mod_lt _ i.pos⟩ ∈ l i) :
    ∃ c : (leviGraph P L).Walk (Sum.inl (p ⟨0, by omega⟩)) (Sum.inl (p ⟨0, by omega⟩)),
      c.IsCycle ∧ c.length = 2 * k ∧
      ∀ u, u ∈ c.support ↔ u ∈ Set.range (Sum.inl ∘ p) ∪ Set.range (Sum.inr ∘ l) := by
  let v : ℕ → P ⊕ L := fun r ↦
    if hr : r < 2 * k then
      if r % 2 = 0 then Sum.inl (p ⟨r / 2, by omega⟩) else Sum.inr (l ⟨r / 2, by omega⟩)
    else Sum.inl (p ⟨0, by omega⟩)
  have hv_adj : ∀ r, r < 2 * k → (leviGraph P L).Adj (v r) (v (r + 1)) := by
    intro r hr
    by_cases he : r % 2 = 0
    · have hr1 : r + 1 < 2 * k := by omega
      have hne : (r + 1) % 2 ≠ 0 := by omega
      have hdiv : (r + 1) / 2 = r / 2 := by omega
      simp only [v, hr, hr1, ↓reduceDIte, he, ↓reduceIte, hne, hdiv]
      exact leviGraph_adj_inl_inr.mpr (hinc ⟨r / 2, by omega⟩).1
    · have hdiv : (r + 1) / 2 = r / 2 + 1 := by omega
      by_cases hr1 : r + 1 < 2 * k
      · have he1 : (r + 1) % 2 = 0 := by omega
        simp only [v, hr, hr1, ↓reduceDIte, he, ↓reduceIte, he1, hdiv]
        have hlt : r / 2 + 1 < k := by omega
        have hi := (hinc ⟨r / 2, by omega⟩).2
        have hmod : ((⟨r / 2, by omega⟩ : Fin k).val + 1) % k = r / 2 + 1 :=
          Nat.mod_eq_of_lt hlt
        simpa [Fin.ext_iff, hmod] using leviGraph_adj_inr_inl.mpr hi
      · have hreq : r = 2 * k - 1 := by omega
        simp only [v, hr, hr1, ↓reduceDIte, he, ↓reduceIte]
        have hdiv_eq : r / 2 = k - 1 := by omega
        have hi := (hinc ⟨r / 2, by omega⟩).2
        have hmod : ((⟨r / 2, by omega⟩ : Fin k).val + 1) % k = 0 := by
          simpa [hdiv_eq] using mod_succ_eq_zero (by omega : 0 < k)
        simpa [Fin.ext_iff, hmod] using leviGraph_adj_inr_inl.mpr hi
  have hv_inj : ∀ r₁ r₂, r₁ < 2 * k → r₂ < 2 * k → v r₁ = v r₂ → r₁ = r₂ := by
    intro r₁ r₂ h₁ h₂ heq
    by_cases e₁ : r₁ % 2 = 0 <;> by_cases e₂ : r₂ % 2 = 0
    · simp only [v, h₁, h₂, ↓reduceDIte, e₁, e₂, ↓reduceIte, Sum.inl.injEq] at heq
      have hf := congrArg Fin.val (hp heq)
      simp only at hf; omega
    · simp [v, h₁, h₂, e₁, e₂] at heq
    · simp [v, h₁, h₂, e₁, e₂] at heq
    · simp only [v, h₁, h₂, ↓reduceDIte, e₁, e₂, ↓reduceIte, Sum.inr.injEq] at heq
      have hf := congrArg Fin.val (hl heq)
      simp only at hf; omega
  have hpath : ∀ m < 2 * k,
      ∃ q : (leviGraph P L).Walk (v 0) (v m),
        q.IsPath ∧ q.length = m ∧
        ∀ u, u ∈ q.support ↔ ∃ r ≤ m, u = v r := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨.nil, SimpleGraph.Walk.IsPath.nil, rfl, fun u ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton, Nat.le_zero, exists_eq_left]
    | succ m ih =>
      intro hm
      obtain ⟨q, hq_path, hq_len, hq_sup⟩ := ih (by omega)
      have hadj : (leviGraph P L).Adj (v m) (v (m + 1)) := hv_adj m (by omega)
      have hnot : v (m + 1) ∉ q.support := by
        intro hmem
        obtain ⟨r, hrm, hr_eq⟩ := (hq_sup _).mp hmem
        exact absurd (hv_inj (m + 1) r (by omega) (by omega) hr_eq) (by omega)
      let q' := q.concat hadj
      refine ⟨q', hq_path.concat hnot hadj, by simp [q', hq_len], fun u ↦ ?_⟩
      simp only [q', SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton, hq_sup]
      constructor
      · rintro (⟨r, hrm, rfl⟩ | rfl)
        · exact ⟨r, by omega, rfl⟩
        · exact ⟨m + 1, le_rfl, rfl⟩
      · rintro ⟨r, hrm, rfl⟩
        rcases eq_or_lt_of_le hrm with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨r, by omega, rfl⟩
  obtain ⟨q, hq_path, hq_len, hq_sup⟩ := hpath (2 * k - 1) (by omega)
  have hclose : (leviGraph P L).Adj (v (2 * k - 1)) (v 0) := by
    have hadj := hv_adj (2 * k - 1) (by omega)
    have hv0 : v (2 * k) = v 0 := by simp [v]
    rwa [show 2 * k - 1 + 1 = 2 * k by omega, hv0] at hadj
  let c0 : (leviGraph P L).Walk (v 0) (v 0) := q.concat hclose
  have hv0_eq : v 0 = Sum.inl (p ⟨0, by omega⟩) := by simp [v, show 0 < 2 * k by omega]
  let c : (leviGraph P L).Walk (Sum.inl (p ⟨0, by omega⟩)) (Sum.inl (p ⟨0, by omega⟩)) :=
    c0.copy hv0_eq hv0_eq
  have hc0 : c0.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length]
    refine ⟨?_, ?_⟩
    · simpa [c0] using hq_path
    · simp [c0, hq_len]; omega
  refine ⟨c, (SimpleGraph.Walk.isCycle_copy _ _).mpr hc0, ?_, fun u ↦ ?_⟩
  · simp [c, c0, hq_len]; omega
  · simp only [c, c0, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_concat,
      List.mem_append, List.mem_singleton, hq_sup, Set.mem_union, Set.mem_range,
      Function.comp_apply]
    constructor
    · rintro (⟨r, hr, rfl⟩ | rfl)
      · by_cases he : r % 2 = 0
        · left; refine ⟨⟨r / 2, by omega⟩, ?_⟩
          simp [v, show r < 2 * k by omega, he]
        · right; refine ⟨⟨r / 2, by omega⟩, ?_⟩
          simp [v, show r < 2 * k by omega, he]
      · left; refine ⟨⟨0, by omega⟩, ?_⟩
        simp [v, show 0 < 2 * k by omega]
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · left; refine ⟨2 * i.val, by omega, ?_⟩
        simp [v, show 2 * i.val < 2 * k by omega]
      · left; refine ⟨2 * i.val + 1, by omega, ?_⟩
        have hmod : (2 * i.val + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
        simp [v, show 2 * i.val + 1 < 2 * k by omega, hdiv]

private lemma cycle_ordinaryPolygon_aux {u₀ : P ⊕ L} {c : (leviGraph P L).Walk u₀ u₀}
    (hc : c.IsCycle) :
    ∃ (k : ℕ) (S : Set (P ⊕ L)),
      2 * k = c.length ∧
      IsOrdinaryPolygonSubgeometry P L k S ∧
      ∀ u, u ∈ S ↔ u ∈ c.support := by
  classical
  obtain ⟨k, hk2⟩ := even_length_of_isCycle_leviGraph hc
  have h4 : 4 ≤ c.length := four_le_length_of_isCycle_leviGraph hc
  have hk_ge2 : 2 ≤ k := by omega
  have hc_pos : 0 < c.length := by omega
  let r0 : ℕ := match u₀ with | Sum.inl _ => 0 | Sum.inr _ => 1
  let u₁ := c.getVert r0
  have hu₁_sup : u₁ ∈ c.support := SimpleGraph.Walk.getVert_mem_support c r0
  let c' : (leviGraph P L).Walk u₁ u₁ := c.rotate u₁ hu₁_sup
  have hc' : c'.IsCycle := hc.rotate hu₁_sup
  have hc'_len : c'.length = 2 * k := (c.length_rotate u₁ hu₁_sup).trans (by omega)
  have hu₁_pt : ∃ p₀ : P, u₁ = Sum.inl p₀ := by
    cases u₀ with
    | inl p₀ => exact ⟨p₀, SimpleGraph.Walk.getVert_zero c⟩
    | inr l₀ =>
      have hadj : (leviGraph P L).Adj (Sum.inr l₀) (c.getVert 1) := by
        simpa using SimpleGraph.Walk.adj_getVert_succ c hc_pos
      rcases hv : c.getVert 1 with p₁ | l₁
      · exact ⟨p₁, hv⟩
      · exact False.elim (by simp [hv] at hadj)
  obtain ⟨p₀, hp₀⟩ := hu₁_pt
  let cP : (leviGraph P L).Walk (Sum.inl p₀) (Sum.inl p₀) := c'.copy hp₀ hp₀
  have hcP : cP.IsCycle := (SimpleGraph.Walk.isCycle_copy _ _).mpr hc'
  have hcP_len : cP.length = 2 * k := by simp [cP, hc'_len]
  have hcP_sup : ∀ w, w ∈ cP.support ↔ w ∈ c.support := fun w ↦ by
    simp [cP, c', SimpleGraph.Walk.mem_support_rotate_iff]
  have hpt_step : ∀ j : ℕ, 2 * j ≤ cP.length →
      ∃ p : P, cP.getVert (2 * j) = Sum.inl p := by
    intro j hj
    induction j with
    | zero => exact ⟨p₀, by simp⟩
    | succ j ih =>
      obtain ⟨pj, hpj⟩ := ih (by omega)
      have hadj1 : (leviGraph P L).Adj (cP.getVert (2 * j)) (cP.getVert (2 * j + 1)) :=
        SimpleGraph.Walk.adj_getVert_succ cP (by omega)
      have hadj2 : (leviGraph P L).Adj (cP.getVert (2 * j + 1)) (cP.getVert (2 * j + 2)) :=
        SimpleGraph.Walk.adj_getVert_succ cP (by omega)
      rw [hpj] at hadj1
      rcases hv1 : cP.getVert (2 * j + 1) with _ | lj
      · exact False.elim (by simp [hv1] at hadj1)
      · rw [hv1] at hadj2
        rcases hv2 : cP.getVert (2 * j + 2) with q | _
        · exact ⟨q, rfl⟩
        · exact False.elim (by simp [hv2] at hadj2)
  have hln_step : ∀ j : ℕ, 2 * j + 1 < cP.length →
      ∃ l : L, cP.getVert (2 * j + 1) = Sum.inr l := by
    intro j hj
    obtain ⟨pj, hpj⟩ := hpt_step j (by omega)
    have hadj : (leviGraph P L).Adj (cP.getVert (2 * j)) (cP.getVert (2 * j + 1)) :=
      SimpleGraph.Walk.adj_getVert_succ cP (by omega)
    rw [hpj] at hadj
    rcases hv1 : cP.getVert (2 * j + 1) with _ | lj
    · exact False.elim (by simp [hv1] at hadj)
    · exact ⟨lj, rfl⟩
  let p : Fin k → P := fun i ↦ Classical.choose (hpt_step i.val (by omega))
  let l : Fin k → L := fun i ↦ Classical.choose (hln_step i.val (by omega))
  have hp_spec : ∀ i : Fin k, Sum.inl (p i) = cP.getVert (2 * i.val) := fun i ↦
    (Classical.choose_spec (hpt_step i.val (by omega))).symm
  have hl_spec : ∀ i : Fin k, Sum.inr (l i) = cP.getVert (2 * i.val + 1) := fun i ↦
    (Classical.choose_spec (hln_step i.val (by omega))).symm
  have hp_inj : Function.Injective p := by
    intro i j hij
    have hget : cP.getVert (2 * i.val) = cP.getVert (2 * j.val) := by
      rw [← hp_spec i, ← hp_spec j, hij]
    have heq := hcP.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hget
    exact Fin.ext (by omega)
  have hl_inj : Function.Injective l := by
    intro i j hij
    have hget : cP.getVert (2 * i.val + 1) = cP.getVert (2 * j.val + 1) := by
      rw [← hl_spec i, ← hl_spec j, hij]
    have heq := hcP.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hget
    exact Fin.ext (by omega)
  have hinc : ∀ i : Fin k, p i ∈ l i ∧ p ⟨(i.val + 1) % k, Nat.mod_lt _ i.pos⟩ ∈ l i := by
    intro i
    have hadj1 : (leviGraph P L).Adj (cP.getVert (2 * i.val)) (cP.getVert (2 * i.val + 1)) :=
      SimpleGraph.Walk.adj_getVert_succ cP (by omega)
    have hadj2 : (leviGraph P L).Adj (cP.getVert (2 * i.val + 1))
        (cP.getVert (2 * i.val + 2)) :=
      SimpleGraph.Walk.adj_getVert_succ cP (by omega)
    rw [← hp_spec i, ← hl_spec i] at hadj1
    refine ⟨leviGraph_adj_inl_inr.mp hadj1, ?_⟩
    by_cases hi : i.val + 1 < k
    · have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt hi
      have hnext : Sum.inl (p ⟨(i.val + 1) % k, Nat.mod_lt _ i.pos⟩) =
          cP.getVert (2 * i.val + 2) := by
        simpa [hmod, show 2 * (i.val + 1) = 2 * i.val + 2 by omega] using
          hp_spec ⟨(i.val + 1) % k, Nat.mod_lt _ i.pos⟩
      rw [← hl_spec i, ← hnext] at hadj2
      exact leviGraph_adj_inr_inl.mp hadj2
    · have hik : i.val = k - 1 := by omega
      have hmod : (i.val + 1) % k = 0 := by
        rw [hik]; exact mod_succ_eq_zero (by omega)
      have h0 : p ⟨(i.val + 1) % k, Nat.mod_lt _ i.pos⟩ = p ⟨0, by omega⟩ := by
        congr 1; exact Fin.ext hmod
      have hget0 : cP.getVert (2 * i.val + 2) = Sum.inl (p ⟨0, by omega⟩) := by
        have hlen : 2 * i.val + 2 = cP.length := by omega
        rw [hlen, SimpleGraph.Walk.getVert_length]
        simpa using (hp_spec ⟨0, by omega⟩).symm
      rw [← hl_spec i, hget0] at hadj2
      simpa [h0] using leviGraph_adj_inr_inl.mp hadj2
  refine ⟨k, Set.range (Sum.inl ∘ p) ∪ Set.range (Sum.inr ∘ l), by omega, ?_, fun u ↦ ?_⟩
  · rw [isOrdinaryPolygonSubgeometry_def]
    exact ⟨hk_ge2, p, l, hp_inj, hl_inj, hinc, rfl⟩
  · rw [← hcP_sup u, SimpleGraph.Walk.mem_support_iff_exists_getVert]
    simp only [Set.mem_union, Set.mem_range, Function.comp_apply]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨2 * i.val, (hp_spec i).symm, by omega⟩
      · exact ⟨2 * i.val + 1, (hl_spec i).symm, by omega⟩
    · rintro ⟨m, hm_eq, hm_le⟩
      by_cases hm_top : m = cP.length
      · left; refine ⟨⟨0, by omega⟩, ?_⟩
        rw [hp_spec, Nat.mul_zero, SimpleGraph.Walk.getVert_zero, ← hm_eq, hm_top,
          SimpleGraph.Walk.getVert_length]
      · by_cases he : m % 2 = 0
        · left; refine ⟨⟨m / 2, by omega⟩, ?_⟩
          rw [hp_spec, show 2 * (m / 2) = m by omega, hm_eq]
        · right; refine ⟨⟨m / 2, by omega⟩, ?_⟩
          rw [hl_spec, show 2 * (m / 2) + 1 = m by omega, hm_eq]

end CyclePolygonBridge

section WeakPolygonStructure

variable {P L : Type*} [Membership P L]

private lemma path_length_eq_dist_of_le_gonality {n : ℕ}
    (hgirth : (leviGraph P L).egirth = (2 * n : ℕ)) {u w : P ⊕ L}
    {r : (leviGraph P L).Walk u w} (hr : r.IsPath) (hlen : r.length ≤ n) :
    r.length = (leviGraph P L).dist u w := by
  classical
  have hreach : (leviGraph P L).Reachable u w := r.reachable
  obtain ⟨s, hs, hslen⟩ := hreach.exists_path_of_dist
  have hle : (leviGraph P L).dist u w ≤ r.length := SimpleGraph.dist_le r
  by_contra hne
  have hlt : s.length < r.length := by omega
  have hrs : r ≠ s := fun h ↦ hlt.ne (congrArg SimpleGraph.Walk.length h).symm
  obtain ⟨_, -, -, c, hc, hclen⟩ := hr.exists_isCycle_length_le_add_of_ne hs hrs
  have hge : 2 * n ≤ c.length := Nat.cast_le.mp (hgirth ▸ hc.egirth_le_length)
  omega

private lemma edist_lt_n_ne_of_adj {n : ℕ} (hconn : (leviGraph P L).Connected)
    (hdiam : (leviGraph P L).ediam = n) {u v z : P ⊕ L}
    (huv : (leviGraph P L).dist u v = n) (hvz : (leviGraph P L).Adj v z) :
    (leviGraph P L).dist u z ≤ n - 1 := by
  have hle : (leviGraph P L).edist u z ≤ n := SimpleGraph.edist_le_ediam.trans hdiam.le
  have hdist_le : (leviGraph P L).dist u z ≤ n := by
    rw [← (hconn u z).coe_dist_eq_edist] at hle
    exact Nat.cast_le.mp hle
  obtain ⟨q, hqlen⟩ := hconn.exists_walk_length_eq_dist u z
  have hne : (leviGraph P L).dist u z ≠ n := by
    intro heq
    obtain ⟨p, hplen⟩ := hconn.exists_walk_length_eq_dist u v
    have hdiff : ((p.concat hvz).append q.reverse).length = 2 * n + 1 := by
      simp [hplen, hqlen, huv, heq]; omega
    obtain ⟨k, hk⟩ := even_length_walk_leviGraph_self ((p.concat hvz).append q.reverse)
    omega
  omega

private lemma dropUntil_length_ge_two_of_ne_penultimate [DecidableEq (P ⊕ L)] {u v' y : P ⊕ L}
    {r' : (leviGraph P L).Walk u v'}
    (hadj : (leviGraph P L).Adj v' y) (hy_ne : y ≠ r'.penultimate) :
    ∀ hmem : y ∈ r'.support, 2 ≤ (r'.dropUntil y hmem).length := by
  intro hmem
  have hdrop_ne : ¬ (r'.dropUntil y hmem).Nil := fun hdn ↦
    hadj.symm.ne ((r'.dropUntil y hmem).eq_of_length_eq_zero
      (SimpleGraph.Walk.length_eq_zero_iff.mpr hdn))
  have hpos : 0 < (r'.dropUntil y hmem).length :=
    SimpleGraph.Walk.not_nil_iff_lt_length.mp hdrop_ne
  by_contra hlt
  have hlen1 : (r'.dropUntil y hmem).length = 1 := by omega
  have hr_pos : 0 < r'.length := by
    have := r'.length_dropUntil_le_length hmem; omega
  have htake_len : (r'.takeUntil y hmem).length = r'.length - 1 := by
    have hsp := congrArg SimpleGraph.Walk.length (r'.take_spec hmem)
    rw [SimpleGraph.Walk.length_append, hlen1] at hsp; omega
  have hy_get : r'.getVert (r'.length - 1) = y := by
    simpa [htake_len] using SimpleGraph.Walk.getVert_length_takeUntil hmem
  have hpen_get : r'.getVert (r'.length - 1) = r'.penultimate := by
    rw [SimpleGraph.Walk.getVert_eq_support_getElem r' (by omega),
      SimpleGraph.Walk.support_getElem_length_sub_one_eq_penultimate]
  exact hy_ne (hy_get.symm.trans hpen_get)

private lemma not_mem_support_of_adj_ne_penultimate {n : ℕ}
    (hgirth : (leviGraph P L).egirth = (2 * n : ℕ)) {u v z : P ⊕ L}
    {p : (leviGraph P L).Walk u v} (hp : p.IsPath) (hlen : p.length + 1 < 2 * n)
    (hadj : (leviGraph P L).Adj v z) (hne : z ≠ p.penultimate) :
    z ∉ p.support := by
  classical
  intro hmem
  let c : (leviGraph P L).Walk z z := (p.dropUntil z hmem).concat hadj
  have hc : c.IsCycle := (SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length).mpr
    ⟨by simpa [c] using hp.dropUntil hmem,
      by have := dropUntil_length_ge_two_of_ne_penultimate hadj hne hmem; simp [c]; omega⟩
  have hge : 2 * n ≤ c.length := Nat.cast_le.mp (hgirth ▸ hc.egirth_le_length)
  have hle := p.length_dropUntil_le_length hmem
  simp [c] at hge; omega

private lemma extend_path_to_length_le {n k : ℕ} (hk : k ≤ n)
    (hgirth : (leviGraph P L).egirth = (2 * n : ℕ))
    (hdeg : ∀ x : P ⊕ L, ∃ y₁ y₂ : P ⊕ L,
      (leviGraph P L).Adj x y₁ ∧ (leviGraph P L).Adj x y₂ ∧ y₁ ≠ y₂)
    {u v : P ⊕ L} (r : (leviGraph P L).Walk u v) (hr : r.IsPath) (hlen : r.length ≤ k) :
    ∃ (w : P ⊕ L) (p : (leviGraph P L).Walk u w),
      p.IsPath ∧ p.length = k ∧ v ∈ p.support := by
  classical
  have hrec : ∀ d : ℕ, ∀ (v' : P ⊕ L) (r' : (leviGraph P L).Walk u v'),
      r'.IsPath → r'.length + d = k → v ∈ r'.support →
      ∃ (w : P ⊕ L) (p : (leviGraph P L).Walk u w),
        p.IsPath ∧ p.length = k ∧ v ∈ p.support := by
    intro d
    induction d with
    | zero => intro v' r' hr' hlen' hv'; exact ⟨v', r', hr', by omega, hv'⟩
    | succ d ih =>
      intro v' r' hr' hlen' hv'
      obtain ⟨y₁, y₂, h₁, h₂, hne⟩ := hdeg v'
      have hy_not_pen : ∃ y : P ⊕ L, (leviGraph P L).Adj v' y ∧
          (r'.Nil ∨ y ≠ r'.penultimate) := by
        by_cases hnil : r'.Nil
        · exact ⟨y₁, h₁, Or.inl hnil⟩
        · by_cases hy1 : y₁ = r'.penultimate
          · exact ⟨y₂, h₂, Or.inr (fun hy2 ↦ hne (hy1.trans hy2.symm))⟩
          · exact ⟨y₁, h₁, Or.inr hy1⟩
      obtain ⟨y, hadj, hcond⟩ := hy_not_pen
      have hy_not_mem : y ∉ r'.support := by
        rcases hcond with hnil | hy_ne
        · cases r' with
          | nil =>
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
            exact hadj.ne.symm
          | cons _ _ => exact False.elim (SimpleGraph.Walk.not_nil_cons hnil)
        · exact not_mem_support_of_adj_ne_penultimate hgirth hr' (by omega) hadj hy_ne
      exact ih y (r'.concat hadj) (hr'.concat hy_not_mem hadj) (by simp; omega)
        (SimpleGraph.Walk.support_subset_support_concat _ _ hv')
  exact hrec (k - r.length) v r hr (by omega) r.end_mem_support

private lemma cycle_of_long_short_paths {n : ℕ} (hn3 : 3 ≤ n)
    (hgirth : (leviGraph P L).egirth = (2 * n : ℕ)) {u v' z : P ⊕ L}
    {p₁ : (leviGraph P L).Walk u v'} (hp₁ : p₁.IsPath) (hp₁_len : p₁.length = n)
    (hv'z : (leviGraph P L).Adj v' z) (hz_not : z ∉ p₁.support)
    {q : (leviGraph P L).Walk u z} (hq : q.IsPath) (hq_le : q.length ≤ n - 1) :
    ∃ c : (leviGraph P L).Walk u u,
      c.IsCycle ∧ c.length = 2 * n ∧ p₁.support ⊆ c.support := by
  classical
  let p' : (leviGraph P L).Walk u z := p₁.concat hv'z
  have hp' : p'.IsPath := hp₁.concat hz_not hv'z
  have hp'_len : p'.length = n + 1 := by simp [p', hp₁_len]
  have hne_uz : u ≠ z := fun huz ↦ by
    subst huz
    have hp'_cyc : p'.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr
      ⟨by simpa [p'] using hp₁, by omega⟩
    have hge : 2 * n ≤ p'.length := Nat.cast_le.mp (hgirth ▸ hp'_cyc.egirth_le_length)
    omega
  have hex_hit : ∃ m : ℕ, 1 ≤ m ∧ m ≤ q.length ∧ q.getVert m ∈ p'.support :=
    ⟨q.length, SimpleGraph.Walk.not_nil_iff_lt_length.mp (SimpleGraph.Walk.not_nil_of_ne hne_uz),
      le_rfl, by rw [SimpleGraph.Walk.getVert_length]; exact p'.end_mem_support⟩
  let m : ℕ := Nat.find hex_hit; have hm_spec := Nat.find_spec hex_hit
  have hm1 : 1 ≤ m := hm_spec.1; have hm_le : m ≤ q.length := hm_spec.2.1
  let x : P ⊕ L := q.getVert m
  have hx_p' : x ∈ p'.support := hm_spec.2.2
  have hx_q : x ∈ q.support := SimpleGraph.Walk.getVert_mem_support q m
  let pa := p'.takeUntil x hx_p'; let qa := q.takeUntil x hx_q
  have hpa : pa.IsPath := hp'.takeUntil hx_p'; have hqa : qa.IsPath := hq.takeUntil hx_q
  have hqa_len : qa.length = m :=
    hq.getVert_injOn (q.length_takeUntil_le_length hx_q) hm_le
      (SimpleGraph.Walk.getVert_length_takeUntil hx_q)
  have hdisj : ∀ w : P ⊕ L, w ∈ pa.support → w ∈ qa.support → w = u ∨ w = x := by
    intro w hw_pa hw_qa
    by_cases hwu : w = u; · exact Or.inl hwu
    by_cases hwx : w = x; · exact Or.inr hwx
    exfalso
    obtain ⟨k, hk_eq, hk_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw_qa
    have hk_q : k ≤ q.length := hk_le.trans (q.length_takeUntil_le_length hx_q)
    have hget_k : q.getVert k = w := by rwa [← SimpleGraph.Walk.getVert_takeUntil hx_q hk_le]
    have hk_pos : 1 ≤ k := by
      by_contra hk0; simp [show k = 0 by omega] at hget_k; exact hwu hget_k.symm
    have hk_lt_m : k < m := by
      have : k ≠ m := fun heq ↦ hwx (hget_k.symm.trans (heq ▸ rfl)); omega
    exact Nat.find_min hex_hit hk_lt_m
      ⟨hk_pos, hk_q, hget_k.symm ▸ p'.support_takeUntil_subset_support hx_p' hw_pa⟩
  have htail_disj : pa.support.tail.Disjoint qa.reverse.support.tail := by
    rw [List.disjoint_left]; intro w hw_pa hw_qa_rev
    have hw_qa' : w ∈ qa.support := by
      have hw_rev := List.mem_of_mem_tail hw_qa_rev
      rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw_rev
    rcases hdisj w (List.mem_of_mem_tail hw_pa) hw_qa' with rfl | rfl
    · exact (List.nodup_cons.mp (pa.cons_tail_support ▸ hpa.support_nodup)).1 hw_pa
    · exact (List.nodup_cons.mp (qa.reverse.cons_tail_support ▸
        hqa.reverse.support_nodup)).1 hw_qa_rev
  have hx_ne_u : x ≠ u := fun hxu ↦ by
    have := hq.getVert_injOn hm_le (Nat.zero_le _) (hxu.trans q.getVert_zero.symm); omega
  have hpa_pos : 1 ≤ pa.length :=
    SimpleGraph.Walk.not_nil_iff_lt_length.mp (SimpleGraph.Walk.not_nil_of_ne hx_ne_u.symm)
  have hcyc_len_eq : pa.length + qa.length = 2 * n := by
    have hnot_11 : ¬ (pa.length = 1 ∧ qa.length = 1) := by
      rintro ⟨hpa1, hqa1⟩
      have hx_p'1 : p'.getVert 1 = x := by
        have h1 := SimpleGraph.Walk.getVert_length_takeUntil hx_p'
        rwa [show (p'.takeUntil x hx_p').length = 1 from hpa1] at h1
      have hx_q1 : q.getVert 1 = x := by
        change q.getVert 1 = q.getVert m; rw [hqa_len.symm.trans hqa1]
      let p_tail := (p'.drop 1).copy hx_p'1 rfl; let q_tail := (q.drop 1).copy hx_q1 rfl
      have hne_tail : p_tail ≠ q_tail := fun heq ↦ by
        have hl := congrArg SimpleGraph.Walk.length heq
        simp [p_tail, q_tail, SimpleGraph.Walk.drop_length, hp'_len] at hl; omega
      obtain ⟨_, -, -, c0, hc0, hc0_len⟩ :=
        ((SimpleGraph.Walk.isPath_copy (p'.drop 1) hx_p'1 rfl).mpr
          (hp'.drop 1)).exists_isCycle_length_le_add_of_ne
          ((SimpleGraph.Walk.isPath_copy (q.drop 1) hx_q1 rfl).mpr (hq.drop 1)) hne_tail
      have hge0 : 2 * n ≤ c0.length := Nat.cast_le.mp (hgirth ▸ hc0.egirth_le_length)
      simp [SimpleGraph.Walk.drop_length, hp'_len] at hc0_len; omega
    have hc_ux := hpa.isCycle_append hqa.reverse htail_disj
      (by rw [SimpleGraph.Walk.length_reverse]; omega)
    have hge : 2 * n ≤ (pa.append qa.reverse).length :=
      Nat.cast_le.mp (hgirth ▸ hc_ux.egirth_le_length)
    have hle_pa : pa.length ≤ n + 1 := (p'.length_takeUntil_le_length hx_p').trans hp'_len.le
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hge; omega
  have hpa_len : pa.length = n + 1 :=
    have hle_pa : pa.length ≤ n + 1 := (p'.length_takeUntil_le_length hx_p').trans hp'_len.le
    by omega
  refine ⟨pa.append qa.reverse, hpa.isCycle_append hqa.reverse htail_disj
    (by rw [SimpleGraph.Walk.length_reverse]; omega), by simp [hcyc_len_eq], ?_⟩
  have hpa_sub : p₁.support ⊆ pa.support := fun w hw ↦ by
    have hw_p' : w ∈ p'.support := p₁.support_subset_support_concat hv'z hw
    rw [← p'.take_spec hx_p', SimpleGraph.Walk.mem_support_append_iff] at hw_p'
    rcases hw_p' with hw_pa | hw_drop
    · exact hw_pa
    · have hdrop_len : (p'.dropUntil x hx_p').length = 0 := by
        have hsp := congrArg SimpleGraph.Walk.length (p'.take_spec hx_p')
        rw [SimpleGraph.Walk.length_append] at hsp
        change pa.length + (p'.dropUntil x hx_p').length = p'.length at hsp; omega
      obtain ⟨j, rfl, hj⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw_drop
      rw [show j = 0 by omega, SimpleGraph.Walk.getVert_zero]; exact pa.end_mem_support
  exact fun w hw ↦ pa.support_subset_support_append_left qa.reverse (hpa_sub hw)

private lemma isWeakGeneralizedPolygon_of_leviGraph {n : ℕ} (hn3 : 3 ≤ n)
    (hdegP : ∀ p : P, ∃ l₁ l₂ : L, p ∈ l₁ ∧ p ∈ l₂ ∧ l₁ ≠ l₂)
    (hdegL : ∀ l : L, ∃ p₁ p₂ : P, p₁ ∈ l ∧ p₂ ∈ l ∧ p₁ ≠ p₂)
    (hconn : (leviGraph P L).Connected)
    (hdiam : (leviGraph P L).ediam = n)
    (hgirth : (leviGraph P L).egirth = (2 * n : ℕ)) :
    IsWeakGeneralizedPolygon P L n := by
  classical
  have hdeg : ∀ u : P ⊕ L, ∃ v₁ v₂ : P ⊕ L,
      (leviGraph P L).Adj u v₁ ∧ (leviGraph P L).Adj u v₂ ∧ v₁ ≠ v₂ := by
    rintro (p | l)
    · obtain ⟨l₁, l₂, h₁, h₂, hne⟩ := hdegP p
      exact ⟨Sum.inr l₁, Sum.inr l₂, leviGraph_adj_inl_inr.mpr h₁,
        leviGraph_adj_inl_inr.mpr h₂, fun h ↦ hne (Sum.inr.inj h)⟩
    · obtain ⟨p₁, p₂, h₁, h₂, hne⟩ := hdegL l
      exact ⟨Sum.inl p₁, Sum.inl p₂, leviGraph_adj_inr_inl.mpr h₁,
        leviGraph_adj_inr_inl.mpr h₂, fun h ↦ hne (Sum.inl.inj h)⟩
  have hnot_acyc : ¬ (leviGraph P L).IsAcyclic := by
    rw [← SimpleGraph.egirth_eq_top, hgirth]; exact ENat.natCast_ne_top _
  obtain ⟨u_cyc, -, -, -⟩ := SimpleGraph.exists_egirth_eq_length.mpr hnot_acyc
  have hshort : ∀ ⦃k : ℕ⦄, 2 ≤ k → k < n → ¬ HasOrdinaryPolygon P L k := by
    intro k hk2 hkn hhas
    obtain ⟨_, p, l, hp, hl, hinc⟩ := hasOrdinaryPolygon_iff.mp hhas
    obtain ⟨c, hc, hclen, -⟩ := ordinaryPolygon_cycle_aux hk2 p l hp hl hinc
    have hge : 2 * n ≤ c.length := Nat.cast_le.mp (hgirth ▸ hc.egirth_le_length)
    omega
  have hex_poly : ∀ u v : P ⊕ L,
      ∃ S : Set (P ⊕ L), IsOrdinaryPolygonSubgeometry P L n S ∧ u ∈ S ∧ v ∈ S := by
    intro u v
    obtain ⟨r, hr_path, hr_len⟩ := hconn.exists_path_of_dist u v
    have hr_le : r.length ≤ n := by
      have hed := SimpleGraph.edist_le_ediam (G := leviGraph P L) (u := u) (v := v)
      rw [← (hconn u v).coe_dist_eq_edist, hdiam] at hed
      exact hr_len ▸ Nat.cast_le.mp hed
    obtain ⟨v', p₁, hp₁_path, hp₁_len, hv_mem⟩ :=
      extend_path_to_length_le le_rfl hgirth hdeg r hr_path hr_le
    have hdist_uv' : (leviGraph P L).dist u v' = n :=
      (path_length_eq_dist_of_le_gonality hgirth hp₁_path hp₁_len.le).symm.trans hp₁_len
    obtain ⟨y₁, y₂, hy₁, hy₂, hyne⟩ := hdeg v'
    obtain ⟨z, hv'z, hz_pen⟩ : ∃ z : P ⊕ L, (leviGraph P L).Adj v' z ∧ z ≠ p₁.penultimate :=
      if h1 : y₁ = p₁.penultimate then ⟨y₂, hy₂, fun h2 ↦ hyne (h1.trans h2.symm)⟩
      else ⟨y₁, hy₁, h1⟩
    have hz_not_mem := not_mem_support_of_adj_ne_penultimate hgirth hp₁_path (by omega) hv'z hz_pen
    obtain ⟨q, hq_path, hq_len⟩ := hconn.exists_path_of_dist u z
    have hq_le : q.length ≤ n - 1 := by
      rw [hq_len]; exact edist_lt_n_ne_of_adj hconn hdiam hdist_uv' hv'z
    obtain ⟨c, hc, hclen, hp₁_sub⟩ :=
      cycle_of_long_short_paths hn3 hgirth hp₁_path hp₁_len hv'z hz_not_mem hq_path hq_le
    obtain ⟨k, S, hk2, hS, hS_sup⟩ := cycle_ordinaryPolygon_aux hc
    have hkn : k = n := by omega
    subst hkn
    exact ⟨S, hS, (hS_sup u).mpr (hp₁_sub p₁.start_mem_support), (hS_sup v).mpr (hp₁_sub hv_mem)⟩
  exact ⟨hn3, ⟨u_cyc⟩, hshort, hex_poly⟩

end WeakPolygonStructure

section PublicLeviAndThicknessAPI

variable {P L : Type*} [Membership P L]

/-- Gonality bound `3 ≤ n` for a weak generalised `n`-gon. -/
lemma IsWeakGeneralizedPolygon.three_le_gonality' {n : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] : 3 ≤ n :=
  hW.three_le_gonality

/-- Every weak generalised `(2 * m)`-gon satisfies `2 ≤ m`. -/
lemma IsWeakGeneralizedPolygon.two_le_of_even {m : ℕ}
    [hW : IsWeakGeneralizedPolygon P L (2 * m)] : 2 ≤ m := by
  have := hW.three_le_gonality; omega

/-- Every weak generalised `n`-gon has a connected Levi incidence graph. -/
lemma IsWeakGeneralizedPolygon.connected_leviGraph {n : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] : (leviGraph P L).Connected := by
  have hpre : (leviGraph P L).Preconnected := fun u v ↦ by
    obtain ⟨S, hS, hu, hv⟩ := hW.exists_polygon_containing u v
    obtain ⟨hk, p, l, hp, hl, hinc, hS_eq⟩ :=
      (isOrdinaryPolygonSubgeometry_def n S).mp hS
    obtain ⟨c, -, -, hc_sup⟩ := ordinaryPolygon_cycle_aux hk p l hp hl hinc
    rw [hS_eq, ← hc_sup] at hu hv
    obtain ⟨_, wu, _⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp hu
    obtain ⟨_, wv, _⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp hv
    exact ⟨wu.append wv.reverse⟩
  exact { preconnected := hpre, nonempty := hW.nonempty_elements }

/-- Extended girth of the Levi graph of a weak generalised `n`-gon equals `2 * n`. -/
lemma IsWeakGeneralizedPolygon.egirth_leviGraph {n : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] : (leviGraph P L).egirth = (2 * n : ℕ) := by
  obtain ⟨u₀⟩ := hW.nonempty_elements
  obtain ⟨S, hS, -, -⟩ := hW.exists_polygon_containing u₀ u₀
  obtain ⟨hk, p, l, hp, hl, hinc, -⟩ := (isOrdinaryPolygonSubgeometry_def n S).mp hS
  obtain ⟨c₀, hc₀, hc₀_len, -⟩ := ordinaryPolygon_cycle_aux hk p l hp hl hinc
  have hle : (leviGraph P L).egirth ≤ (2 * n : ℕ) := by
    simpa [hc₀_len] using hc₀.egirth_le_length
  refine le_antisymm hle (SimpleGraph.le_egirth.mpr fun a w hw ↦ ?_)
  obtain ⟨k, S', hk2, hS', -⟩ := cycle_ordinaryPolygon_aux hw
  have hk_ge2 : 2 ≤ k := ((isOrdinaryPolygonSubgeometry_def k S').mp hS').1
  have hnot_lt : ¬ k < n := fun hlt ↦
    hW.no_short_polygon hk_ge2 hlt ((hasOrdinaryPolygon_def k).mpr ⟨S', hS'⟩)
  change ((2 * n : ℕ) : ℕ∞) ≤ (w.length : ℕ∞)
  exact Nat.cast_le.mpr (by omega)

/-- Extended diameter of the Levi graph of a weak generalised `n`-gon equals `n`. -/
lemma IsWeakGeneralizedPolygon.ediam_leviGraph {n : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] : (leviGraph P L).ediam = n := by
  classical
  have hconn := IsWeakGeneralizedPolygon.connected_leviGraph (P := P) (L := L) (n := n)
  have hgirth := IsWeakGeneralizedPolygon.egirth_leviGraph (P := P) (L := L) (n := n)
  have hdiam_le : (leviGraph P L).ediam ≤ n := by
    refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
    obtain ⟨S, hS, hu, hv⟩ := hW.exists_polygon_containing u v
    obtain ⟨hk, p, l, hp, hl, hinc, hS_eq⟩ := (isOrdinaryPolygonSubgeometry_def n S).mp hS
    obtain ⟨c, hc, hc_len, hc_sup⟩ := ordinaryPolygon_cycle_aux hk p l hp hl hinc
    rw [hS_eq, ← hc_sup] at hu hv
    let c' := c.rotate u hu
    have hc'_len : c'.length = 2 * n := (c.length_rotate u hu).trans hc_len
    have hv' : v ∈ c'.support := (c.mem_support_rotate_iff u hu).mpr hv
    let w₁ := c'.takeUntil v hv'
    let w₂ := (c'.dropUntil v hv').reverse
    have hsum : w₁.length + w₂.length = 2 * n := by
      have hsp := congrArg SimpleGraph.Walk.length (c'.take_spec hv')
      rw [SimpleGraph.Walk.length_append, hc'_len] at hsp
      simpa [w₁, w₂, SimpleGraph.Walk.length_reverse] using hsp
    by_cases h1 : w₁.length ≤ n
    · exact w₁.edist_le.trans (Nat.cast_le.mpr h1)
    · exact w₂.edist_le.trans (Nat.cast_le.mpr (by omega))
  refine le_antisymm hdiam_le ?_
  obtain ⟨u₀⟩ := hW.nonempty_elements
  obtain ⟨S, hS, -, -⟩ := hW.exists_polygon_containing u₀ u₀
  obtain ⟨hk, p, l, hp, hl, hinc, -⟩ := (isOrdinaryPolygonSubgeometry_def n S).mp hS
  obtain ⟨c₀, hc₀, hc₀_len, -⟩ := ordinaryPolygon_cycle_aux hk p l hp hl hinc
  let v := c₀.getVert n
  let w_half : (leviGraph P L).Walk (Sum.inl (p ⟨0, by omega⟩)) v := c₀.take n
  have hw_path : w_half.IsPath := SimpleGraph.Walk.isPath_of_isSubwalk
    (c₀.take_isSubwalk_take (by omega) : w_half.IsSubwalk c₀.dropLast)
    (SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length.mp hc₀).1
  have hw_len : w_half.length = n := by
    simp [w_half, SimpleGraph.Walk.take_length, show n ≤ c₀.length by omega]
  have hdist : (leviGraph P L).dist (Sum.inl (p ⟨0, by omega⟩)) v = n :=
    (path_length_eq_dist_of_le_gonality hgirth hw_path hw_len.le).symm.trans hw_len
  calc ((n : ℕ) : ℕ∞)
      = ((leviGraph P L).dist (Sum.inl (p ⟨0, by omega⟩)) v : ℕ∞) := by rw [hdist]
    _ = (leviGraph P L).edist (Sum.inl (p ⟨0, by omega⟩)) v := (hconn _ v).coe_dist_eq_edist
    _ ≤ (leviGraph P L).ediam := SimpleGraph.edist_le_ediam

/-- Every weak generalised `n`-gon is partial linear. -/
lemma IsWeakGeneralizedPolygon.partialLinear {n : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] : PartialLinear P L := by
  rw [partialLinear_iff_six_le_egirth_leviGraph, hW.egirth_leviGraph]
  change ((6 : ℕ) : ℕ∞) ≤ (2 * n : ℕ)
  exact Nat.cast_le.mpr (by have := hW.three_le_gonality; omega)

/-- Every point of a weak generalised `n`-gon lies on at least `2` distinct lines. -/
lemma IsWeakGeneralizedPolygon.two_le_linesThrough {n : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] (x : P) :
    ∃ l₁ l₂ : L, x ∈ l₁ ∧ x ∈ l₂ ∧ l₁ ≠ l₂ := by
  obtain ⟨S, hS, hx, -⟩ := hW.exists_polygon_containing (Sum.inl x) (Sum.inl x)
  obtain ⟨hk, p, l, hp, hl, hinc, hS_eq⟩ := (isOrdinaryPolygonSubgeometry_def n S).mp hS
  rw [hS_eq] at hx
  simp only [Set.mem_union, Set.mem_range, Function.comp_apply, Sum.inl.injEq,
    reduceCtorEq, exists_false, or_false] at hx
  obtain ⟨i, rfl⟩ := hx
  let i_prev : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ i.pos⟩
  have hmod_prev : (i_prev.val + 1) % n = i.val := by
    by_cases hi0 : i.val = 0
    · simp [i_prev, hi0, Nat.mod_eq_of_lt (show n - 1 < n by omega),
        mod_succ_eq_zero (show 0 < n by omega)]
    · have hval : (i.val + n - 1) % n = i.val - 1 := by
        rw [show i.val + n - 1 = (i.val - 1) + 1 * n by omega, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega)]
      simp [i_prev, hval, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
  have hp_prev : p i ∈ l i_prev := by
    have hi2 := (hinc i_prev).2
    rwa [show (⟨(i_prev.val + 1) % n, Nat.mod_lt _ i_prev.pos⟩ : Fin n) = i from
      Fin.ext hmod_prev] at hi2
  have hne_idx : i ≠ i_prev := fun heq ↦ by
    have hv := congrArg Fin.val heq; simp only [i_prev] at hv
    by_cases hi0 : i.val = 0
    · simp [hi0, Nat.mod_eq_of_lt (show n - 1 < n by omega)] at hv; omega
    · rw [show i.val + n - 1 = (i.val - 1) + 1 * n by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)] at hv; omega
  exact ⟨l i, l i_prev, (hinc i).1, hp_prev, hl.ne hne_idx⟩

/-- Every line of a weak generalised `n`-gon contains at least `2` distinct points. -/
lemma IsWeakGeneralizedPolygon.two_le_pointsOn {n : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] (y : L) :
    ∃ p₁ p₂ : P, p₁ ∈ y ∧ p₂ ∈ y ∧ p₁ ≠ p₂ := by
  obtain ⟨S, hS, hy, -⟩ := hW.exists_polygon_containing (Sum.inr y) (Sum.inr y)
  obtain ⟨hk, p, l, hp, hl, hinc, hS_eq⟩ := (isOrdinaryPolygonSubgeometry_def n S).mp hS
  rw [hS_eq] at hy
  simp only [Set.mem_union, Set.mem_range, Function.comp_apply, reduceCtorEq,
    exists_false, Sum.inr.injEq, false_or] at hy
  obtain ⟨i, rfl⟩ := hy
  let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩
  have hne : i ≠ j := fun heq ↦ by
    have hv := congrArg Fin.val heq; simp only [j] at hv
    by_cases hi : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hi] at hv; omega
    · rw [show i.val = n - 1 by omega, mod_succ_eq_zero (by omega)] at hv; omega
  exact ⟨p i, p j, (hinc i).1, (hinc i).2, hp.ne hne⟩

/-- Every weak generalised `n`-gon has at least two distinct points. -/
lemma IsWeakGeneralizedPolygon.nontrivial_points {n : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] : Nontrivial P := by
  obtain ⟨p₀ | l₀⟩ := hW.nonempty_elements
  · obtain ⟨l₁, -⟩ := hW.two_le_linesThrough p₀
    obtain ⟨p₁, p₂, -, -, hne⟩ := hW.two_le_pointsOn l₁
    exact ⟨⟨p₁, p₂, hne⟩⟩
  · obtain ⟨p₁, p₂, -, -, hne⟩ := hW.two_le_pointsOn l₀
    exact ⟨⟨p₁, p₂, hne⟩⟩

/-- Every weak generalised `n`-gon has at least two distinct lines. -/
lemma IsWeakGeneralizedPolygon.nontrivial_lines {n : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] : Nontrivial L := by
  obtain ⟨p₀ | l₀⟩ := hW.nonempty_elements
  · obtain ⟨l₁, l₂, -, -, hne⟩ := hW.two_le_linesThrough p₀
    exact ⟨⟨l₁, l₂, hne⟩⟩
  · obtain ⟨p₁, -⟩ := hW.two_le_pointsOn l₀
    obtain ⟨l₁, l₂, -, -, hne⟩ := hW.two_le_linesThrough p₁
    exact ⟨⟨l₁, l₂, hne⟩⟩

/-- The point set of a weak generalised `n`-gon is nonempty. -/
lemma IsWeakGeneralizedPolygon.nonempty_points {n : ℕ}
    [IsWeakGeneralizedPolygon P L n] : Nonempty P :=
  have := IsWeakGeneralizedPolygon.nontrivial_points (P := P) (L := L) (n := n)
  inferInstance

/-- The line set of a weak generalised `n`-gon is nonempty. -/
lemma IsWeakGeneralizedPolygon.nonempty_lines {n : ℕ}
    [IsWeakGeneralizedPolygon P L n] : Nonempty L :=
  have := IsWeakGeneralizedPolygon.nontrivial_lines (P := P) (L := L) (n := n)
  inferInstance

/-- The dual configuration `(Dual L, Dual P)` of a weak generalised `n`-gon is a weak generalised
`n`-gon. -/
lemma IsWeakGeneralizedPolygon.dual {n : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] : IsWeakGeneralizedPolygon (Dual L) (Dual P) n := by
  have hconn : (leviGraph (Dual L) (Dual P)).Connected :=
    (dualLeviGraphIso P L).connected_iff.mpr hW.connected_leviGraph
  have hdiam : (leviGraph (Dual L) (Dual P)).ediam = n := by
    have h1 := SimpleGraph.ediam_le_of_edist_le fun u v ↦
      ((dualLeviGraphIso P L).edist_eq u v).symm.trans_le SimpleGraph.edist_le_ediam
    have h2 := SimpleGraph.ediam_le_of_edist_le fun u v ↦
      ((dualLeviGraphIso P L).symm.edist_eq u v).symm.trans_le SimpleGraph.edist_le_ediam
    exact (le_antisymm h1 h2).trans hW.ediam_leviGraph
  exact isWeakGeneralizedPolygon_of_leviGraph hW.three_le_gonality
    (fun l ↦ let ⟨p₁, p₂, h₁, h₂, hne⟩ := hW.two_le_pointsOn (Dual.ofDual l)
      ⟨Dual.toDual p₁, Dual.toDual p₂, h₁, h₂, Dual.toDual.injective.ne hne⟩)
    (fun p ↦ let ⟨l₁, l₂, h₁, h₂, hne⟩ := hW.two_le_linesThrough (Dual.ofDual p)
      ⟨Dual.toDual l₁, Dual.toDual l₂, h₁, h₂, Dual.toDual.injective.ne hne⟩)
    hconn hdiam ((dualLeviGraphIso P L).egirth_eq.trans hW.egirth_leviGraph)

/-- Registered typeclass instance for the dual of a weak generalised `n`-gon. -/
instance Dual.instIsWeakGeneralizedPolygon {n : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] : IsWeakGeneralizedPolygon (Dual L) (Dual P) n :=
  hW.dual

/-- In any weak generalised `n`-gon of order `(s, t)`, `1 ≤ s`. -/
lemma IsWeakGeneralizedPolygon.one_le_left {n s t : ℕ}
    [IsWeakGeneralizedPolygon P L n] [HasPolygonOrder P L s t] : 1 ≤ s := by
  obtain ⟨l₀⟩ := IsWeakGeneralizedPolygon.nonempty_lines (P := P) (L := L) (n := n)
  obtain ⟨p₁, p₂, h₁, h₂, hne⟩ :=
    IsWeakGeneralizedPolygon.two_le_pointsOn (P := P) (L := L) (n := n) l₀
  have hfin := HasPolygonOrder.finite_pointsOn_set (P := P) (L := L) (s := s) (t := t) l₀
  have hle : ({p₁, p₂} : Set P).ncard ≤ {p : P | p ∈ l₀}.ncard :=
    Set.ncard_le_ncard (fun x hx ↦ by rcases hx with rfl | rfl <;> assumption) hfin
  rw [Set.ncard_pair hne, HasPolygonOrder.ncard_pointsOn (s := s) (t := t) l₀] at hle
  omega

/-- In any weak generalised `n`-gon of order `(s, t)`, `1 ≤ t`. -/
lemma IsWeakGeneralizedPolygon.one_le_right {n s t : ℕ}
    [IsWeakGeneralizedPolygon P L n] [HasPolygonOrder P L s t] : 1 ≤ t := by
  let _ := IsWeakGeneralizedPolygon.dual (P := P) (L := L) (n := n)
  exact IsWeakGeneralizedPolygon.one_le_left (P := Dual L) (L := Dual P) (n := n) (s := t) (t := s)

/-- Characterization of weak generalised `n`-gons via the Levi incidence graph
(`\label{incidenceGraph}`, `main.tex` lines 118–125). Note that `(leviGraph P L).ediam = n` with
`3 ≤ n` and `∃ p₁ p₂ : P, p₁ ≠ p₂` already implies connectivity since `n ≠ ⊤` on a nonempty
vertex set. -/
theorem isWeakGeneralizedPolygon_iff_leviGraph {n : ℕ} (hn3 : 3 ≤ n)
    (hpt2 : ∃ p₁ p₂ : P, p₁ ≠ p₂)
    (hdegP : ∀ p : P, ∃ l₁ l₂ : L, p ∈ l₁ ∧ p ∈ l₂ ∧ l₁ ≠ l₂)
    (hdegL : ∀ l : L, ∃ p₁ p₂ : P, p₁ ∈ l ∧ p₂ ∈ l ∧ p₁ ≠ p₂) :
    IsWeakGeneralizedPolygon P L n ↔
      (leviGraph P L).ediam = n ∧ (leviGraph P L).egirth = (2 * n : ℕ) := by
  refine ⟨fun hW ↦ ⟨@IsWeakGeneralizedPolygon.ediam_leviGraph P L _ n hW,
      @IsWeakGeneralizedPolygon.egirth_leviGraph P L _ n hW⟩,
    fun ⟨hdiam, hgirth⟩ ↦ ?_⟩
  obtain ⟨p₁, -, -⟩ := hpt2
  have : Nonempty (P ⊕ L) := ⟨Sum.inl p₁⟩
  have hconn : (leviGraph P L).Connected :=
    (leviGraph P L).connected_of_ediam_ne_top (hdiam ▸ ENat.natCast_ne_top n)
  exact isWeakGeneralizedPolygon_of_leviGraph hn3 hdegP hdegL hconn hdiam hgirth

private lemma dist_triangle_of_connected (hconn : (leviGraph P L).Connected) (u v w : P ⊕ L) :
    (leviGraph P L).dist u w ≤ (leviGraph P L).dist u v + (leviGraph P L).dist v w := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist v w
  simpa [hp, hq] using SimpleGraph.dist_le (p.append q)

private lemma dist_adj_le_one {u v : P ⊕ L} (h : (leviGraph P L).Adj u v) :
    (leviGraph P L).dist u v ≤ 1 := by
  simpa using SimpleGraph.dist_le (.cons h .nil)

private lemma getVert_concat_of_le {u v w : P ⊕ L} (p : (leviGraph P L).Walk u v)
    (h : (leviGraph P L).Adj v w) {i : ℕ} (hi : i ≤ p.length) :
    (p.concat h).getVert i = p.getVert i := by
  rw [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append']; simp [hi]

private lemma getVert_take_one {u v : P ⊕ L} :
    ∀ (p : (leviGraph P L).Walk u v) {k : ℕ}, 1 ≤ k → (p.take k).getVert 1 = p.getVert 1
  | .nil, _, _ => rfl
  | .cons _ q, _ + 1, _ =>
    (SimpleGraph.Walk.getVert_zero (q.take _)).trans (SimpleGraph.Walk.getVert_zero q).symm

private lemma dist_opp_sub_one {n : ℕ} (hconn : (leviGraph P L).Connected)
    (hdiam : (leviGraph P L).ediam = n) {u v u' w : P ⊕ L} (huv : (leviGraph P L).dist u v = n)
    (hvw : (leviGraph P L).Adj v w) (huu' : (leviGraph P L).Adj u u')
    (hu'w : (leviGraph P L).dist u' w = n) : (leviGraph P L).dist u w = n - 1 := by
  have := edist_lt_n_ne_of_adj hconn hdiam huv hvw
  have := dist_triangle_of_connected hconn u' u w; have := dist_adj_le_one huu'.symm; omega

private lemma dist_drop_of_isPath {n : ℕ} (hgirth : (leviGraph P L).egirth = (2 * n : ℕ))
    {u v w : P ⊕ L} (p : (leviGraph P L).Walk u v) (hp : p.IsPath) {i : ℕ}
    (hw : p.getVert i = w) (hlen : p.length - i ≤ n) :
    (leviGraph P L).dist w v = p.length - i := by
  let p' : (leviGraph P L).Walk w v := (p.drop i).copy hw rfl
  have hp'_len : p'.length = p.length - i := by simp [p', SimpleGraph.Walk.drop_length]
  exact (path_length_eq_dist_of_le_gonality hgirth
    ((SimpleGraph.Walk.isPath_copy _ _ _).mpr (hp.drop i))
    (by simpa [SimpleGraph.Walk.drop_length] using hlen)).symm.trans hp'_len

private lemma dist_take_of_isPath {n : ℕ} (hgirth : (leviGraph P L).egirth = (2 * n : ℕ))
    {u v w : P ⊕ L} (p : (leviGraph P L).Walk u v) (hp : p.IsPath) {i : ℕ}
    (hi : i ≤ p.length) (hw : p.getVert i = w) (hin : i ≤ n) :
    (leviGraph P L).dist u w = i := by
  let p' : (leviGraph P L).Walk u w := (p.take i).copy rfl hw
  have hp'_len : p'.length = i := by simp [p', SimpleGraph.Walk.take_length, hi]
  exact (path_length_eq_dist_of_le_gonality hgirth ((SimpleGraph.Walk.isPath_copy _ _ _).mpr
    (SimpleGraph.Walk.isPath_of_isSubwalk (p.isSubwalk_take i) hp))
    (by simpa [SimpleGraph.Walk.take_length, hi] using hin)).symm.trans hp'_len

private lemma existsUnique_adj_dist_sub_one {n k : ℕ}
    (hconn : (leviGraph P L).Connected) (hgirth : (leviGraph P L).egirth = (2 * n : ℕ))
    {u v : P ⊕ L} (hk1 : 1 ≤ k) (hkn : k < n) (huv : (leviGraph P L).dist u v = k) :
    ∃! z : P ⊕ L, (leviGraph P L).Adj v z ∧ (leviGraph P L).dist u z = k - 1 := by
  classical
  have hex : ∃ z : P ⊕ L, (leviGraph P L).Adj v z ∧ (leviGraph P L).dist u z = k - 1 := by
    obtain ⟨r, hr_path, hr_len⟩ := hconn.exists_path_of_dist u v
    rcases hrv : r.reverse with _ | @⟨_, z, _, hadj, q⟩
    · have hc := congrArg SimpleGraph.Walk.length hrv
      rw [SimpleGraph.Walk.length_reverse, hr_len, huv] at hc; simp at hc; omega
    · have hq_path := ((SimpleGraph.Walk.cons_isPath_iff hadj q).mp (hrv ▸ hr_path.reverse)).1
      have hq_len : q.reverse.length = k - 1 := by
        have hc := congrArg SimpleGraph.Walk.length hrv
        rw [SimpleGraph.Walk.length_reverse, hr_len, huv] at hc
        simp only [SimpleGraph.Walk.length_cons] at hc; rw [SimpleGraph.Walk.length_reverse]; omega
      exact ⟨z, hadj,
        (path_length_eq_dist_of_le_gonality hgirth hq_path.reverse (by omega)).symm.trans hq_len⟩
  obtain ⟨z, hz_adj, hz_dist⟩ := hex
  refine ⟨z, ⟨hz_adj, hz_dist⟩, fun z' ⟨hz'_adj, hz'_dist⟩ ↦ ?_⟩
  by_contra hne
  have hnot_mem : ∀ {w : P ⊕ L} (q : (leviGraph P L).Walk w u), q.length = k - 1 → v ∉ q.support :=
    fun q hq_len hmem ↦ by
      have := SimpleGraph.dist_le (q.dropUntil v hmem); have := q.length_dropUntil_le_length hmem
      rw [SimpleGraph.dist_comm] at huv; omega
  obtain ⟨q₁, hq₁_path, hq₁_len⟩ := hconn.exists_path_of_dist z' u
  obtain ⟨q₂, hq₂_path, hq₂_len⟩ := hconn.exists_path_of_dist z u
  rw [SimpleGraph.dist_comm, hz'_dist] at hq₁_len; rw [SimpleGraph.dist_comm, hz_dist] at hq₂_len
  let p₁ := SimpleGraph.Walk.cons hz'_adj q₁; let p₂ := SimpleGraph.Walk.cons hz_adj q₂
  have hp₁ := (SimpleGraph.Walk.cons_isPath_iff hz'_adj q₁).mpr ⟨hq₁_path, hnot_mem q₁ hq₁_len⟩
  have hp₂ := (SimpleGraph.Walk.cons_isPath_iff hz_adj q₂).mpr ⟨hq₂_path, hnot_mem q₂ hq₂_len⟩
  have hp_ne : p₁ ≠ p₂ := fun hp ↦ hne (by simpa [p₁, p₂] using congrArg SimpleGraph.Walk.snd hp)
  obtain ⟨_, -, -, c, hc, hclen⟩ := hp₁.exists_isCycle_length_le_add_of_ne hp₂ hp_ne
  have hge : 2 * n ≤ c.length := Nat.cast_le.mp (hgirth ▸ hc.egirth_le_length)
  simp only [SimpleGraph.Walk.length_cons, hq₁_len, hq₂_len] at hclen; omega

private lemma dist_adj_eq_add_one_of_ne {n k : ℕ}
    (hconn : (leviGraph P L).Connected) (hgirth : (leviGraph P L).egirth = (2 * n : ℕ))
    {u v z z' : P ⊕ L} (hk1 : 1 ≤ k) (hkn : k < n) (huv : (leviGraph P L).dist u v = k)
    (hvz : (leviGraph P L).Adj v z) (huz : (leviGraph P L).dist u z = k - 1)
    (hvz' : (leviGraph P L).Adj v z') (hne : z' ≠ z) :
    (leviGraph P L).dist u z' = k + 1 := by
  have := dist_triangle_of_connected hconn u v z'; have := dist_adj_le_one hvz'
  have := dist_triangle_of_connected hconn u z' v; have := dist_adj_le_one hvz'.symm
  obtain ⟨p, hplen⟩ := hconn.exists_walk_length_eq_dist u v
  obtain ⟨q, hqlen⟩ := hconn.exists_walk_length_eq_dist u z'
  obtain ⟨t, ht⟩ := even_length_walk_leviGraph_self ((p.concat hvz').append q.reverse)
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat,
    SimpleGraph.Walk.length_reverse, hplen, hqlen, huv] at ht
  have hne_sub : (leviGraph P L).dist u z' ≠ k - 1 := fun heq ↦ by
    obtain ⟨_, _, huniq⟩ := existsUnique_adj_dist_sub_one hconn hgirth hk1 hkn huv
    exact hne ((huniq z' ⟨hvz', heq⟩).trans (huniq z ⟨hvz, huz⟩).symm)
  omega

private def DegThree (u : P ⊕ L) : Prop :=
  ∃ z₁ z₂ z₃ : P ⊕ L, (leviGraph P L).Adj u z₁ ∧ (leviGraph P L).Adj u z₂ ∧
    (leviGraph P L).Adj u z₃ ∧ z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃

private lemma DegThree.exists_adj_ne {u : P ⊕ L} (hu : DegThree (P := P) (L := L) u)
    (z₁ z₂ : P ⊕ L) : ∃ y : P ⊕ L, (leviGraph P L).Adj u y ∧ y ≠ z₁ ∧ y ≠ z₂ := by
  obtain ⟨y₁, y₂, y₃, hy₁, hy₂, hy₃, h₁₂, h₁₃, h₂₃⟩ := hu
  by_cases h1 : y₁ = z₁ ∨ y₁ = z₂
  · by_cases h2 : y₂ = z₁ ∨ y₂ = z₂
    · refine ⟨y₃, hy₃, ?_, ?_⟩ <;> intro h <;>
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
        first | exact h₁₂ rfl | exact h₁₃ h.symm | exact h₂₃ h.symm
    · exact ⟨y₂, hy₂, fun h ↦ h2 (Or.inl h), fun h ↦ h2 (Or.inr h)⟩
  · exact ⟨y₁, hy₁, fun h ↦ h1 (Or.inl h), fun h ↦ h1 (Or.inr h)⟩

private lemma deg3_of_opposite {n : ℕ} (hn3 : 3 ≤ n) (hconn : (leviGraph P L).Connected)
    (hdiam : (leviGraph P L).ediam = n) (hgirth : (leviGraph P L).egirth = (2 * n : ℕ))
    {u w : P ⊕ L} (hu : DegThree (P := P) (L := L) u) (huw : (leviGraph P L).dist u w = n) :
    DegThree (P := P) (L := L) w := by
  obtain ⟨y₁, y₂, y₃, hy₁, hy₂, hy₃, h₁₂, h₁₃, h₂₃⟩ := hu
  have hstep : ∀ y : P ⊕ L, (leviGraph P L).Adj u y →
      ∃ z : P ⊕ L, (leviGraph P L).Adj w z ∧ (leviGraph P L).dist y z = n - 2 := fun y huy ↦ by
    have := edist_lt_n_ne_of_adj hconn hdiam (SimpleGraph.dist_comm.trans huw) huy
    have htri := dist_triangle_of_connected hconn w y u; have := dist_adj_le_one huy.symm
    rw [SimpleGraph.dist_comm, huw] at htri
    have hyw : (leviGraph P L).dist y w = n - 1 := by rw [SimpleGraph.dist_comm]; omega
    obtain ⟨z, ⟨hwz, hyz⟩, _⟩ := existsUnique_adj_dist_sub_one hconn hgirth
      (by omega : 1 ≤ n - 1) (by omega : n - 1 < n) hyw
    exact ⟨z, hwz, by omega⟩
  obtain ⟨z₁, hwz₁, hyz₁⟩ := hstep y₁ hy₁; obtain ⟨z₂, hwz₂, hyz₂⟩ := hstep y₂ hy₂
  obtain ⟨z₃, hwz₃, hyz₃⟩ := hstep y₃ hy₃
  have hinj : ∀ {y y' z : P ⊕ L}, (leviGraph P L).Adj u y → (leviGraph P L).Adj u y' →
      (leviGraph P L).Adj w z → (leviGraph P L).dist y z = n - 2 →
      (leviGraph P L).dist y' z = n - 2 → y = y' := fun {y y' z} huy huy' hwz hyz hy'z ↦ by
    have := dist_triangle_of_connected hconn z y u; have := dist_adj_le_one huy.symm
    have : (leviGraph P L).dist z y = n - 2 := SimpleGraph.dist_comm.trans hyz
    have := dist_triangle_of_connected hconn w z u; have := dist_adj_le_one hwz
    have : (leviGraph P L).dist w u = n := SimpleGraph.dist_comm.trans huw
    obtain ⟨_, _, huniq⟩ := existsUnique_adj_dist_sub_one hconn hgirth
      (by omega : 1 ≤ n - 1) (by omega : n - 1 < n) (by omega : (leviGraph P L).dist z u = n - 1)
    rw [SimpleGraph.dist_comm] at hyz hy'z
    exact (huniq y ⟨huy, by omega⟩).trans (huniq y' ⟨huy', by omega⟩).symm
  exact ⟨z₁, z₂, z₃, hwz₁, hwz₂, hwz₃, fun h ↦ h₁₂ (hinj hy₁ hy₂ hwz₁ hyz₁ (h ▸ hyz₂)),
    fun h ↦ h₁₃ (hinj hy₁ hy₃ hwz₁ hyz₁ (h ▸ hyz₃)),
    fun h ↦ h₂₃ (hinj hy₂ hy₃ hwz₂ hyz₂ (h ▸ hyz₃))⟩

private lemma cycle_two_n_add_two_first_ne_shortest {n : ℕ} (hn3 : 3 ≤ n)
    (hgirth : (leviGraph P L).egirth = (2 * n : ℕ)) {x y : P ⊕ L} {c : (leviGraph P L).Walk x x}
    (hc : c.IsCycle) (hc_len : c.length = 2 * n + 2) (hy : y = c.getVert (n + 1))
    {q : (leviGraph P L).Walk x y} (hq : q.IsPath) (hq_len : q.length ≤ n) (hq_pos : 1 ≤ q.length) :
    q.getVert 1 ≠ c.getVert 1 := by
  classical
  intro heq
  let c_arc : (leviGraph P L).Walk (q.getVert 1) y :=
    ((c.take (n + 1)).drop 1).copy ((getVert_take_one c (by omega)).trans heq.symm) hy.symm
  have hsub : (c.take (n + 1)).IsSubwalk c.dropLast := by
    change (c.take (n + 1)).IsSubwalk (c.take (c.length - 1))
    exact c.take_isSubwalk_take (by omega)
  have hc_arc_path : c_arc.IsPath := (SimpleGraph.Walk.isPath_copy _ _ _).mpr
    ((SimpleGraph.Walk.isPath_of_isSubwalk hsub
      (SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length.mp hc).1).drop 1)
  have hc_arc_len : c_arc.length = n := by
    simp only [c_arc, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length,
      SimpleGraph.Walk.take_length]; omega
  have hq_drop_len : (q.drop 1).length = q.length - 1 := SimpleGraph.Walk.drop_length q 1
  have hne : c_arc ≠ q.drop 1 := fun h ↦ by have := congrArg SimpleGraph.Walk.length h; omega
  obtain ⟨_, -, -, c0, hc0, hc0_len⟩ :=
    hc_arc_path.exists_isCycle_length_le_add_of_ne (hq.drop 1) hne
  have hge : 2 * n ≤ c0.length := Nat.cast_le.mp (hgirth ▸ hc0.egirth_le_length)
  omega

private lemma deg3_of_mem_cycle_two_n_add_two {n : ℕ} (hn3 : 3 ≤ n)
    (hconn : (leviGraph P L).Connected) (hdiam : (leviGraph P L).ediam = n)
    (hgirth : (leviGraph P L).egirth = (2 * n : ℕ)) {u₀ : P ⊕ L} {c : (leviGraph P L).Walk u₀ u₀}
    (hc : c.IsCycle) (hc_len : c.length = 2 * n + 2) {x : P ⊕ L} (hx : x ∈ c.support) :
    DegThree (P := P) (L := L) x := by
  classical
  obtain ⟨c', hc', hc'_len⟩ :
      ∃ c' : (leviGraph P L).Walk x x, c'.IsCycle ∧ c'.length = 2 * n + 2 :=
    ⟨c.rotate x hx, hc.rotate hx, (c.length_rotate x hx).trans hc_len⟩
  let y := c'.getVert (n + 1)
  have hxy_ne : x ≠ y := fun hxy ↦ by
    have h0 : c'.getVert 0 = c'.getVert (n + 1) := by simpa [y] using hxy
    have := hc'.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) h0; omega
  have hdist_le : (leviGraph P L).dist x y ≤ n := by
    have hed := SimpleGraph.edist_le_ediam (G := leviGraph P L) (u := x) (v := y)
    rw [← (hconn x y).coe_dist_eq_edist, hdiam] at hed; exact Nat.cast_le.mp hed
  obtain ⟨q, hq_path, hq_len⟩ := hconn.exists_path_of_dist x y
  have hq_pos : 1 ≤ q.length :=
    SimpleGraph.Walk.not_nil_iff_lt_length.mp (SimpleGraph.Walk.not_nil_of_ne hxy_ne)
  have hz₁ : (leviGraph P L).Adj x (c'.getVert 1) := by
    simpa using c'.adj_getVert_succ (by omega : 0 < c'.length)
  have hrev1 : c'.reverse.getVert 1 = c'.getVert (2 * n + 1) := by
    rw [SimpleGraph.Walk.getVert_reverse, hc'_len, show 2 * n + 2 - 1 = 2 * n + 1 by omega]
  have hz₂ : (leviGraph P L).Adj x (c'.getVert (2 * n + 1)) := by
    have hadj := c'.reverse.adj_getVert_succ (i := 0)
      (by rw [SimpleGraph.Walk.length_reverse, hc'_len]; omega)
    rwa [SimpleGraph.Walk.getVert_zero, hrev1] at hadj
  have hz₃ : (leviGraph P L).Adj x (q.getVert 1) := by simpa using q.adj_getVert_succ hq_pos
  have h₁₂ : c'.getVert 1 ≠ c'.getVert (2 * n + 1) := fun h ↦ by
    have := hc'.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) h; omega
  have h₃₁ := cycle_two_n_add_two_first_ne_shortest hn3 hgirth hc' hc'_len rfl hq_path
    (by omega) hq_pos
  have hrev_y : y = c'.reverse.getVert (n + 1) := by
    rw [SimpleGraph.Walk.getVert_reverse, hc'_len]
    simp [y, show 2 * n + 2 - (n + 1) = n + 1 by omega]
  have h₃₂ : q.getVert 1 ≠ c'.getVert (2 * n + 1) := hrev1 ▸
    cycle_two_n_add_two_first_ne_shortest hn3 hgirth hc'.reverse
      (by rw [SimpleGraph.Walk.length_reverse, hc'_len]) hrev_y hq_path (by omega) hq_pos
  exact ⟨_, _, _, hz₁, hz₂, hz₃, h₁₂, h₃₁.symm, h₃₂.symm⟩

private lemma deg3_of_adj_both {n : ℕ} (hn3 : 3 ≤ n) (hconn : (leviGraph P L).Connected)
    (hdiam : (leviGraph P L).ediam = n) (hgirth : (leviGraph P L).egirth = (2 * n : ℕ))
    (hdeg2 : ∀ x : P ⊕ L, ∃ y₁ y₂ : P ⊕ L,
      (leviGraph P L).Adj x y₁ ∧ (leviGraph P L).Adj x y₂ ∧ y₁ ≠ y₂)
    {u v y : P ⊕ L} (huv : (leviGraph P L).Adj u v) (huy : (leviGraph P L).Adj u y)
    (hu : DegThree (P := P) (L := L) u) (hv : DegThree (P := P) (L := L) v) :
    DegThree (P := P) (L := L) y := by
  classical
  by_cases hyv : y = v
  · exact hyv ▸ hv
  · obtain ⟨y₃, huy₃, hy₃_v, hy₃_y⟩ := hu.exists_adj_ne v y
    let r : (leviGraph P L).Walk u y₃ := SimpleGraph.Walk.cons huy₃ .nil
    have hr := (SimpleGraph.Walk.cons_isPath_iff huy₃ .nil).mpr ⟨.nil, by simp [huy₃.ne]⟩
    obtain ⟨w, p, hp_path, hp_len, hy₃_sup⟩ :=
      extend_path_to_length_le (by omega : n - 1 ≤ n) hgirth hdeg2 r hr (by simp [r]; omega)
    have hwu : (leviGraph P L).dist w u = n - 1 := by
      rw [SimpleGraph.dist_comm]
      exact (path_length_eq_dist_of_le_gonality hgirth hp_path (by omega)).symm.trans hp_len
    have hwy₃ : (leviGraph P L).dist w y₃ = n - 2 := by
      have htake_pos : 1 ≤ (p.takeUntil y₃ hy₃_sup).length :=
        SimpleGraph.Walk.not_nil_iff_lt_length.mp fun hn ↦ huy₃.ne.symm
          ((p.takeUntil y₃ hy₃_sup).eq_of_length_eq_zero
            (SimpleGraph.Walk.length_eq_zero_iff.mpr hn)).symm
      have hsp := congrArg SimpleGraph.Walk.length (p.take_spec hy₃_sup)
      rw [SimpleGraph.Walk.length_append, hp_len] at hsp
      have hle := (SimpleGraph.dist_le (p.dropUntil y₃ hy₃_sup)).trans (by omega : _ ≤ n - 2)
      have := dist_triangle_of_connected hconn w y₃ u; have := dist_adj_le_one huy₃.symm
      rw [SimpleGraph.dist_comm] at hle; omega
    have hwv : (leviGraph P L).dist v w = n := by
      rw [SimpleGraph.dist_comm]
      have := dist_adj_eq_add_one_of_ne hconn hgirth (by omega : 1 ≤ n - 1)
        (by omega : n - 1 < n) hwu huy₃ hwy₃ huv hy₃_v.symm; omega
    have hwy : (leviGraph P L).dist w y = n := by
      have := dist_adj_eq_add_one_of_ne hconn hgirth (by omega : 1 ≤ n - 1)
        (by omega : n - 1 < n) hwu huy₃ hwy₃ huy hy₃_y.symm; omega
    exact deg3_of_opposite hn3 hconn hdiam hgirth
      (deg3_of_opposite hn3 hconn hdiam hgirth hv hwv) hwy

/-- Equivalence between `(GP3)` (existence of an `(n + 1)`-gon subgeometry) and `(GP3')` (every
point on `≥ 3` lines and every line on `≥ 3` points) in a weak generalised `n`-gon
(`\label{thickAlt}`, `main.tex` lines 101–107). -/
theorem hasOrdinaryPolygon_succ_iff_three_le {n : ℕ} [hW : IsWeakGeneralizedPolygon P L n] :
    HasOrdinaryPolygon P L (n + 1) ↔
      (∀ p : P, ∃ l₁ l₂ l₃ : L,
        p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃) ∧
      (∀ l : L, ∃ p₁ p₂ p₃ : P,
        p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃) := by
  classical
  have hn3 := hW.three_le_gonality
  have hconn := IsWeakGeneralizedPolygon.connected_leviGraph (P := P) (L := L) (n := n)
  have hdiam := IsWeakGeneralizedPolygon.ediam_leviGraph (P := P) (L := L) (n := n)
  have hgirth := IsWeakGeneralizedPolygon.egirth_leviGraph (P := P) (L := L) (n := n)
  have hdeg2 : ∀ x : P ⊕ L, ∃ y₁ y₂ : P ⊕ L,
      (leviGraph P L).Adj x y₁ ∧ (leviGraph P L).Adj x y₂ ∧ y₁ ≠ y₂ := by
    rintro (p | l)
    · obtain ⟨_, _, h₁, h₂, hne⟩ := hW.two_le_linesThrough p
      exact ⟨_, _, leviGraph_adj_inl_inr.mpr h₁, leviGraph_adj_inl_inr.mpr h₂,
        fun h ↦ hne (Sum.inr.inj h)⟩
    · obtain ⟨_, _, h₁, h₂, hne⟩ := hW.two_le_pointsOn l
      exact ⟨_, _, leviGraph_adj_inr_inl.mpr h₁, leviGraph_adj_inr_inl.mpr h₂,
        fun h ↦ hne (Sum.inl.inj h)⟩
  constructor
  · intro hsucc
    obtain ⟨_, p, l, hp, hl, hinc⟩ := hasOrdinaryPolygon_iff.mp hsucc
    obtain ⟨c, hc, hc_len, -⟩ :=
      ordinaryPolygon_cycle_aux (by omega : 2 ≤ n + 1) p l hp hl hinc
    have hc_len' : c.length = 2 * n + 2 := by omega
    let u₀ := c.getVert 0; let v₀ := c.getVert 1
    have hu₀_deg := deg3_of_mem_cycle_two_n_add_two hn3 hconn hdiam hgirth hc hc_len'
      (c.getVert_mem_support 0)
    have hv₀_deg := deg3_of_mem_cycle_two_n_add_two hn3 hconn hdiam hgirth hc hc_len'
      (c.getVert_mem_support 1)
    have hu₀v₀ : (leviGraph P L).Adj u₀ v₀ := c.adj_getVert_succ (by omega : 0 < c.length)
    have hprop : ∀ {a b : P ⊕ L} (q : (leviGraph P L).Walk a b), ∀ a', (leviGraph P L).Adj a' a →
        DegThree (P := P) (L := L) a' → DegThree (P := P) (L := L) a →
        DegThree (P := P) (L := L) b := by
      intro a b q; induction q with
      | nil => intro _ _ _ ha; exact ha
      | @cons a x b hax q' ih =>
        intro a' ha'a ha' ha
        exact ih a hax ha (deg3_of_adj_both hn3 hconn hdiam hgirth hdeg2 ha'a.symm hax ha ha')
    have hdeg3 : ∀ w : P ⊕ L, DegThree (P := P) (L := L) w := fun w ↦ by
      obtain ⟨q⟩ := hconn u₀ w; exact hprop q v₀ hu₀v₀.symm hv₀_deg hu₀_deg
    refine ⟨fun pt ↦ ?_, fun ln ↦ ?_⟩
    · obtain ⟨z₁, z₂, z₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ := hdeg3 (Sum.inl pt)
      rcases z₁ with _ | l₁; · exact False.elim h₁
      rcases z₂ with _ | l₂; · exact False.elim h₂
      rcases z₃ with _ | l₃; · exact False.elim h₃
      exact ⟨l₁, l₂, l₃, h₁, h₂, h₃, fun h ↦ h₁₂ (congrArg _ h),
        fun h ↦ h₁₃ (congrArg _ h), fun h ↦ h₂₃ (congrArg _ h)⟩
    · obtain ⟨z₁, z₂, z₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ := hdeg3 (Sum.inr ln)
      rcases z₁ with p₁ | _; swap; · exact False.elim h₁
      rcases z₂ with p₂ | _; swap; · exact False.elim h₂
      rcases z₃ with p₃ | _; swap; · exact False.elim h₃
      exact ⟨p₁, p₂, p₃, h₁, h₂, h₃, fun h ↦ h₁₂ (congrArg _ h),
        fun h ↦ h₁₃ (congrArg _ h), fun h ↦ h₂₃ (congrArg _ h)⟩
  · rintro ⟨hpt3, hln3⟩
    have hdeg3 : ∀ x : P ⊕ L, DegThree (P := P) (L := L) x := by
      rintro (pt | ln)
      · obtain ⟨_, _, _, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ := hpt3 pt
        exact ⟨_, _, _, leviGraph_adj_inl_inr.mpr h₁, leviGraph_adj_inl_inr.mpr h₂,
          leviGraph_adj_inl_inr.mpr h₃,
          fun h ↦ h₁₂ (Sum.inr.inj h), fun h ↦ h₁₃ (Sum.inr.inj h), fun h ↦ h₂₃ (Sum.inr.inj h)⟩
      · obtain ⟨_, _, _, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ := hln3 ln
        exact ⟨_, _, _, leviGraph_adj_inr_inl.mpr h₁, leviGraph_adj_inr_inl.mpr h₂,
          leviGraph_adj_inr_inl.mpr h₃,
          fun h ↦ h₁₂ (Sum.inl.inj h), fun h ↦ h₁₃ (Sum.inl.inj h), fun h ↦ h₂₃ (Sum.inl.inj h)⟩
    obtain ⟨c₀⟩ := hW.nonempty_elements
    obtain ⟨cn, p₀, hp₀, hp₀_len, -⟩ := extend_path_to_length_le le_rfl hgirth hdeg2
      (.nil : (leviGraph P L).Walk c₀ c₀) .nil (by simp)
    let c₁ := p₀.getVert 1; let c₂ := p₀.getVert 2
    have hc₀₁ : (leviGraph P L).Adj c₀ c₁ := by
      simpa [c₁] using p₀.adj_getVert_succ (by omega : 0 < p₀.length)
    have hc₁₂ : (leviGraph P L).Adj c₁ c₂ := p₀.adj_getVert_succ (by omega : 1 < p₀.length)
    have hdist_c₀_cn : (leviGraph P L).dist c₀ cn = n :=
      (path_length_eq_dist_of_le_gonality hgirth hp₀ hp₀_len.le).symm.trans hp₀_len
    obtain ⟨cn1, hcn_adj, hcn1_ne_pen, -⟩ := (hdeg3 cn).exists_adj_ne p₀.penultimate p₀.penultimate
    have hcn1_not := not_mem_support_of_adj_ne_penultimate hgirth hp₀ (by omega) hcn_adj hcn1_ne_pen
    obtain ⟨p₁, hp₁, hp₁_len, hp₁_get1, hp₁_get2, hp₁_pen⟩ :
        ∃ p₁ : (leviGraph P L).Walk c₀ cn1, p₁.IsPath ∧ p₁.length = n + 1 ∧
          p₁.getVert 1 = c₁ ∧ p₁.getVert 2 = c₂ ∧ p₁.penultimate = cn :=
      ⟨p₀.concat hcn_adj, hp₀.concat hcn1_not hcn_adj, by simp [hp₀_len],
        getVert_concat_of_le p₀ hcn_adj (by omega), getVert_concat_of_le p₀ hcn_adj (by omega),
        SimpleGraph.Walk.penultimate_concat p₀ hcn_adj⟩
    have hdist_c₁_cn1 : (leviGraph P L).dist c₁ cn1 = n := by
      have := dist_drop_of_isPath hgirth p₁ hp₁ hp₁_get1 (by omega); omega
    have hdist_c₀_cn1 := dist_opp_sub_one hconn hdiam hdist_c₀_cn hcn_adj hc₀₁ hdist_c₁_cn1
    obtain ⟨v₁, ⟨hv₁_adj, hv₁_dist⟩, -⟩ := existsUnique_adj_dist_sub_one hconn hgirth
      (by omega : 1 ≤ n - 1) (by omega : n - 1 < n) hdist_c₀_cn1
    obtain ⟨cn2, hcn1_adj, hcn2_ne_cn, hcn2_ne_v1⟩ := (hdeg3 cn1).exists_adj_ne cn v₁
    have hcn2_not := not_mem_support_of_adj_ne_penultimate hgirth hp₁ (by omega)
      hcn1_adj (hp₁_pen ▸ hcn2_ne_cn)
    obtain ⟨p₂, hp₂, hp₂_len, hp₂_get1, hp₂_get2, hp₂_get_n1⟩ :
        ∃ p₂ : (leviGraph P L).Walk c₀ cn2, p₂.IsPath ∧ p₂.length = n + 2 ∧
          p₂.getVert 1 = c₁ ∧ p₂.getVert 2 = c₂ ∧ p₂.getVert (n + 1) = cn1 :=
      ⟨p₁.concat hcn1_adj, hp₁.concat hcn2_not hcn1_adj, by simp [hp₁_len],
        (getVert_concat_of_le p₁ hcn1_adj (by omega)).trans hp₁_get1,
        (getVert_concat_of_le p₁ hcn1_adj (by omega)).trans hp₁_get2,
        by rw [getVert_concat_of_le p₁ hcn1_adj (by omega), ← hp₁_len,
          SimpleGraph.Walk.getVert_length]⟩
    have hdist_c₀_cn2 : (leviGraph P L).dist c₀ cn2 = n := by
      have := dist_adj_eq_add_one_of_ne hconn hgirth (by omega : 1 ≤ n - 1)
        (by omega : n - 1 < n) hdist_c₀_cn1 hv₁_adj hv₁_dist hcn1_adj hcn2_ne_v1; omega
    have hdist_c₂_cn2 : (leviGraph P L).dist c₂ cn2 = n := by
      have := dist_drop_of_isPath hgirth p₂ hp₂ hp₂_get2 (by omega); omega
    have hdist_c₁_cn2 : (leviGraph P L).dist c₁ cn2 = n - 1 := by
      have hle := edist_lt_n_ne_of_adj hconn hdiam (SimpleGraph.dist_comm.trans hdist_c₀_cn2) hc₀₁
      have := dist_triangle_of_connected hconn c₂ c₁ cn2; have := dist_adj_le_one hc₁₂.symm
      rw [SimpleGraph.dist_comm] at hle; omega
    obtain ⟨w₁, ⟨hw₁_adj, hw₁_dist⟩, -⟩ := existsUnique_adj_dist_sub_one hconn hgirth
      (by omega : 1 ≤ n - 1) (by omega : n - 1 < n) hdist_c₁_cn2
    obtain ⟨y, hy_adj, hy_ne_cn1, hy_ne_w1⟩ := (hdeg3 cn2).exists_adj_ne cn1 w₁
    have hdist_c₁_y : (leviGraph P L).dist c₁ y = n := by
      have := dist_adj_eq_add_one_of_ne hconn hgirth (by omega : 1 ≤ n - 1)
        (by omega : n - 1 < n) hdist_c₁_cn2 hw₁_adj hw₁_dist hy_adj hy_ne_w1; omega
    have hdist_c₀_y := dist_opp_sub_one hconn hdiam hdist_c₀_cn2 hy_adj hc₀₁ hdist_c₁_y
    obtain ⟨q₀, hq₀_path, hq₀_len⟩ := hconn.exists_path_of_dist y c₀
    rw [SimpleGraph.dist_comm, hdist_c₀_y] at hq₀_len
    have hcn2_not_q0 : cn2 ∉ q₀.support := fun hmem ↦ by
      have := SimpleGraph.dist_le (q₀.dropUntil cn2 hmem)
      have := q₀.length_dropUntil_le_length hmem
      rw [SimpleGraph.dist_comm] at hdist_c₀_cn2; omega
    obtain ⟨Q, hQ, hQ_len, hQ_tail⟩ : ∃ Q : (leviGraph P L).Walk cn2 c₀,
        Q.IsPath ∧ Q.length = n ∧ Q.support.tail = q₀.support :=
      ⟨SimpleGraph.Walk.cons hy_adj q₀,
        (SimpleGraph.Walk.cons_isPath_iff hy_adj q₀).mpr ⟨hq₀_path, hcn2_not_q0⟩,
        by simp [hq₀_len]; omega, rfl⟩
    have htail_disj : p₂.support.tail.Disjoint Q.support.tail := by
      rw [List.disjoint_left]; intro w hw_p₂ hw_Q
      have hw_q0 : w ∈ q₀.support := hQ_tail ▸ hw_Q
      have hw_ne_c₀ : w ≠ c₀ := fun heq ↦
        (List.nodup_cons.mp (p₂.cons_tail_support ▸ hp₂.support_nodup)).1 (heq ▸ hw_p₂)
      have hw_ne_cn2 : w ≠ cn2 := fun heq ↦ hcn2_not_q0 (heq ▸ hw_q0)
      obtain ⟨i, hi_eq, hi_le⟩ :=
        SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (List.mem_of_mem_tail hw_p₂)
      have hi_pos : 1 ≤ i := by
        by_contra h0; simp [show i = 0 by omega] at hi_eq; exact hw_ne_c₀ hi_eq.symm
      have hi_lt : i ≤ n + 1 := by
        by_contra htop
        have htop' : i = p₂.length := by omega
        rw [htop', SimpleGraph.Walk.getVert_length] at hi_eq; exact hw_ne_cn2 hi_eq.symm
      rcases (by omega : i = 1 ∨ i = n + 1 ∨ (2 ≤ i ∧ i ≤ n)) with rfl | rfl | ⟨hi2, hin⟩
      · rw [hp₂_get1] at hi_eq; have hc₁_q0 : c₁ ∈ q₀.support := hi_eq ▸ hw_q0
        have := SimpleGraph.dist_le (q₀.takeUntil c₁ hc₁_q0)
        have := q₀.length_takeUntil_le_length hc₁_q0
        rw [SimpleGraph.dist_comm] at hdist_c₁_y; omega
      · rw [hp₂_get_n1] at hi_eq; have hcn1_q0 : cn1 ∈ q₀.support := hi_eq ▸ hw_q0
        have hle := SimpleGraph.dist_le (q₀.dropUntil cn1 hcn1_q0)
        have hsp := congrArg SimpleGraph.Walk.length (q₀.take_spec hcn1_q0)
        rw [SimpleGraph.Walk.length_append, hq₀_len] at hsp; rw [SimpleGraph.dist_comm] at hle
        exact hy_ne_cn1 ((q₀.takeUntil cn1 hcn1_q0).eq_of_length_eq_zero (by omega))
      · have hw_Q_sup : w ∈ Q.support := List.mem_of_mem_tail hw_Q
        have := dist_take_of_isPath hgirth p₂ hp₂ hi_le hi_eq hin
        have := dist_drop_of_isPath hgirth p₂ hp₂ hi_eq (by omega)
        have hQ_sp := congrArg SimpleGraph.Walk.length (Q.take_spec hw_Q_sup)
        rw [SimpleGraph.Walk.length_append, hQ_len] at hQ_sp
        have hle1 := SimpleGraph.dist_le (Q.takeUntil w hw_Q_sup)
        have hle2 := SimpleGraph.dist_le (Q.dropUntil w hw_Q_sup)
        rw [SimpleGraph.dist_comm] at hle1 hle2; omega
    let c := p₂.append Q
    have hc := hp₂.isCycle_append hQ htail_disj (by omega)
    have hc_len : c.length = 2 * (n + 1) := by simp [c, hp₂_len, hQ_len]; omega
    obtain ⟨k, S, hk2, hS, -⟩ := cycle_ordinaryPolygon_aux hc
    rw [show (p₂.append Q).length = 2 * (n + 1) from hc_len] at hk2
    have hk_eq : k = n + 1 := by omega
    exact (hasOrdinaryPolygon_def (n + 1)).mpr ⟨S, hk_eq ▸ hS⟩

/-- Equivalence between `IsThickGeneralizedPolygon P L n` and upstream
`Configuration.IsGeneralizedPolygon P L n` (`main.tex` line 109). -/
theorem isThickGeneralizedPolygon_iff_isGeneralizedPolygon {n : ℕ} :
    IsThickGeneralizedPolygon P L n ↔ Configuration.IsGeneralizedPolygon P L n := by
  constructor
  · intro hT
    let _ := hT.toIsWeakGeneralizedPolygon
    obtain ⟨hpt3, hln3⟩ := hasOrdinaryPolygon_succ_iff_three_le.mp hT.has_succ_polygon
    exact ⟨hT.three_le_gonality,
      IsWeakGeneralizedPolygon.connected_leviGraph (P := P) (L := L) (n := n),
      IsWeakGeneralizedPolygon.ediam_leviGraph (P := P) (L := L) (n := n),
      IsWeakGeneralizedPolygon.egirth_leviGraph (P := P) (L := L) (n := n), hln3, hpt3⟩
  · intro hG
    let hW := isWeakGeneralizedPolygon_of_leviGraph hG.three_le_gonality
      (fun p ↦ let ⟨l₁, l₂, _, h₁, h₂, _, hne, _⟩ := hG.three_le_linesThrough p
        ⟨l₁, l₂, h₁, h₂, hne⟩)
      (fun l ↦ let ⟨p₁, p₂, _, h₁, h₂, _, hne, _⟩ := hG.three_le_pointsOn l
        ⟨p₁, p₂, h₁, h₂, hne⟩)
      hG.connected_leviGraph hG.ediam_leviGraph hG.egirth_leviGraph
    exact isThickGeneralizedPolygon_iff.mpr
      ⟨hW, hasOrdinaryPolygon_succ_iff_three_le.mpr
        ⟨hG.three_le_linesThrough, hG.three_le_pointsOn⟩⟩

/-- Bridge from `IsThickGeneralizedPolygon P L n` to `Configuration.IsGeneralizedPolygon P L n`. -/
lemma IsThickGeneralizedPolygon.toIsGeneralizedPolygon {n : ℕ}
    [hT : IsThickGeneralizedPolygon P L n] : Configuration.IsGeneralizedPolygon P L n :=
  isThickGeneralizedPolygon_iff_isGeneralizedPolygon.mp hT

/-- Bridge from `Configuration.IsGeneralizedPolygon P L n` to `IsThickGeneralizedPolygon P L n`. -/
lemma IsThickGeneralizedPolygon.of_isGeneralizedPolygon {n : ℕ}
    [hG : Configuration.IsGeneralizedPolygon P L n] : IsThickGeneralizedPolygon P L n :=
  isThickGeneralizedPolygon_iff_isGeneralizedPolygon.mpr hG

/-- The dual configuration `(Dual L, Dual P)` of a thick generalised `n`-gon is a thick
generalised `n`-gon. -/
lemma IsThickGeneralizedPolygon.dual {n : ℕ}
    [hT : IsThickGeneralizedPolygon P L n] : IsThickGeneralizedPolygon (Dual L) (Dual P) n :=
  have := hT.toIsGeneralizedPolygon
  IsThickGeneralizedPolygon.of_isGeneralizedPolygon

/-- Registered typeclass instance for the dual of a thick generalised `n`-gon. -/
instance Dual.instIsThickGeneralizedPolygon {n : ℕ}
    [hT : IsThickGeneralizedPolygon P L n] : IsThickGeneralizedPolygon (Dual L) (Dual P) n :=
  hT.dual

/-- In a weak generalised `(2 * m)`-gon, every point `p` and line `l` have odd Levi-graph
distance `2 * d - 1` with `1 ≤ d ≤ m`. -/
theorem exists_edist_point_line_odd {m : ℕ} [IsWeakGeneralizedPolygon P L (2 * m)]
    (p : P) (l : L) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ m ∧
      (leviGraph P L).edist (Sum.inl p) (Sum.inr l) = (2 * d - 1 : ℕ) := by
  have hconn := IsWeakGeneralizedPolygon.connected_leviGraph (P := P) (L := L) (n := 2 * m)
  have hdiam := IsWeakGeneralizedPolygon.ediam_leviGraph (P := P) (L := L) (n := 2 * m)
  have hed_le : (leviGraph P L).edist (Sum.inl p) (Sum.inr l) ≤ (2 * m : ℕ) :=
    SimpleGraph.edist_le_ediam.trans hdiam.le
  obtain ⟨k, hk⟩ := odd_dist_leviGraph_inl_inr (lt_of_le_of_lt hed_le (ENat.natCast_lt_top _))
  have hdist_le : (leviGraph P L).dist (Sum.inl p) (Sum.inr l) ≤ 2 * m := by
    rw [← (hconn _ _).coe_dist_eq_edist] at hed_le; exact Nat.cast_le.mp hed_le
  refine ⟨k + 1, by omega, by omega, ?_⟩
  rw [← (hconn _ _).coe_dist_eq_edist, hk, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

/-- If `(leviGraph P L).edist (Sum.inl p) (Sum.inr l) = 2 * d - 1` (`1 ≤ d ≤ m`) in a weak
generalised `(2 * m)`-gon, there is a unique point `w ∈ l` at distance `2 * d - 2` from `p`, and
every other point `w' ∈ l` lies at distance `2 * d` from `p`. -/
theorem existsUnique_point_edist_even_of_line {m d : ℕ}
    [IsWeakGeneralizedPolygon P L (2 * m)] (hd1 : 1 ≤ d) (hdm : d ≤ m) {p : P} {l : L}
    (hed : (leviGraph P L).edist (Sum.inl p) (Sum.inr l) = (2 * d - 1 : ℕ)) :
    ∃! w : P, w ∈ l ∧
      (leviGraph P L).edist (Sum.inl p) (Sum.inl w) = (2 * d - 2 : ℕ) ∧
      ∀ w' : P, w' ∈ l → w' ≠ w →
        (leviGraph P L).edist (Sum.inl p) (Sum.inl w') = (2 * d : ℕ) := by
  have hm2 : 2 ≤ m := IsWeakGeneralizedPolygon.two_le_of_even (P := P) (L := L) (m := m)
  have hconn := IsWeakGeneralizedPolygon.connected_leviGraph (P := P) (L := L) (n := 2 * m)
  have hgirth := IsWeakGeneralizedPolygon.egirth_leviGraph (P := P) (L := L) (n := 2 * m)
  have hdist : (leviGraph P L).dist (Sum.inl p) (Sum.inr l) = 2 * d - 1 := by
    rw [← (hconn _ _).coe_dist_eq_edist] at hed; exact Nat.cast_injective hed
  obtain ⟨z, ⟨hz_adj, hz_dist⟩, hz_uniq⟩ := existsUnique_adj_dist_sub_one hconn hgirth
    (by omega : 1 ≤ 2 * d - 1) (by omega : 2 * d - 1 < 2 * m) hdist
  rcases z with w | l'
  · have hwl : w ∈ l := leviGraph_adj_inr_inl.mp hz_adj
    have hwd : (leviGraph P L).edist (Sum.inl p) (Sum.inl w) = (2 * d - 2 : ℕ) := by
      rw [← (hconn _ _).coe_dist_eq_edist, hz_dist, show 2 * d - 1 - 1 = 2 * d - 2 by omega]
    have hw_other : ∀ w' : P, w' ∈ l → w' ≠ w →
        (leviGraph P L).edist (Sum.inl p) (Sum.inl w') = (2 * d : ℕ) := fun w' hw'l hne ↦ by
      have hdist' := dist_adj_eq_add_one_of_ne hconn hgirth (by omega : 1 ≤ 2 * d - 1)
        (by omega : 2 * d - 1 < 2 * m) hdist hz_adj hz_dist
        (leviGraph_adj_inr_inl.mpr hw'l) (fun h ↦ hne (Sum.inl.inj h))
      rw [← (hconn _ _).coe_dist_eq_edist, hdist', show 2 * d - 1 + 1 = 2 * d by omega]
    refine ⟨w, ⟨hwl, hwd, hw_other⟩, fun w' ⟨hw'l, hw'd, _⟩ ↦ ?_⟩
    have hw'_dist : (leviGraph P L).dist (Sum.inl p) (Sum.inl w') = 2 * d - 1 - 1 := by
      rw [← (hconn _ _).coe_dist_eq_edist] at hw'd; have := Nat.cast_injective hw'd; omega
    exact Sum.inl.inj (hz_uniq (Sum.inl w') ⟨leviGraph_adj_inr_inl.mpr hw'l, hw'_dist⟩)
  · exact False.elim (not_leviGraph_adj_inr_inr hz_adj)

/-- Unique closest point on a line (`\label{uniqueClosest}`, `main.tex` lines 130–133): in a
weak generalised `(2 * m)`-gon, every line `l` contains a unique point `w` minimizing the
Levi-graph extended distance from a given point `p`. -/
theorem existsUnique_closest_point {m : ℕ} [IsWeakGeneralizedPolygon P L (2 * m)]
    (p : P) (l : L) :
    ∃! w : P, w ∈ l ∧ ∀ w' : P, w' ∈ l →
      (leviGraph P L).edist (Sum.inl p) (Sum.inl w) ≤
        (leviGraph P L).edist (Sum.inl p) (Sum.inl w') := by
  obtain ⟨d, hd1, hdm, hed⟩ := exists_edist_point_line_odd (m := m) p l
  obtain ⟨w, ⟨hwl, hwd, hw_other⟩, _⟩ := existsUnique_point_edist_even_of_line hd1 hdm hed
  refine ⟨w, ⟨hwl, fun w' hw'l ↦ ?_⟩, fun w' ⟨hw'l, hw'min⟩ ↦ ?_⟩
  · by_cases hw' : w' = w
    · subst hw'; exact le_rfl
    · rw [hwd, hw_other w' hw'l hw']; exact Nat.cast_le.mpr (by omega)
  · by_contra hne
    have hle := hw'min w hwl
    rw [hwd, hw_other w' hw'l hne] at hle
    have := Nat.cast_le.mp hle; omega

/-- Support of the weighted point vector `weightedPointVec` (`\label{cxDef}`, `main.tex`
lines 684–685) when no partial alternating geometric sum `altGeomSum F s j` (`j < m`) vanishes. -/
theorem support_weightedPointVec_eq {F : Type*} [CommRing F] {m s : ℕ}
    [IsWeakGeneralizedPolygon P L (2 * m)]
    (hnonvanish : ∀ j : ℕ, j < m → altGeomSum F s j ≠ 0) (v : P) :
    Function.support (weightedPointVec F P L m s v) =
      pointBall P L (2 * (m : ℤ) - 2) (Sum.inl v) := by
  refine Set.Subset.antisymm (support_weightedPointVec_subset m s v) fun w hw ↦ ?_
  have hm2 : 2 ≤ m := IsWeakGeneralizedPolygon.two_le_of_even (P := P) (L := L) (m := m)
  rw [mem_pointBall_iff] at hw
  have htoNat : (2 * (m : ℤ) - 2).toNat = 2 * m - 2 := by omega
  have hw_le : (leviGraph P L).edist (Sum.inl v) (Sum.inl w) ≤ (2 * m - 2 : ℕ) := by
    simpa [htoNat] using hw.2
  have hconn := IsWeakGeneralizedPolygon.connected_leviGraph (P := P) (L := L) (n := 2 * m)
  obtain ⟨k, hk⟩ := even_dist_leviGraph_inl_inl (lt_of_le_of_lt hw_le (ENat.natCast_lt_top _))
  have hdist_le : (leviGraph P L).dist (Sum.inl v) (Sum.inl w) ≤ 2 * m - 2 := by
    rw [← (hconn _ _).coe_dist_eq_edist] at hw_le; exact Nat.cast_le.mp hw_le
  have hk_eq : (leviGraph P L).dist (Sum.inl v) (Sum.inl w) = 2 * k := by omega
  have hed : (leviGraph P L).edist (Sum.inl v) (Sum.inl w) = (2 * k : ℕ) := by
    rw [← (hconn _ _).coe_dist_eq_edist, hk_eq]
  rw [Function.mem_support, weightedPointVec_apply_of_edist_eq_two_mul (by omega : k < m) hed]
  exact hnonvanish (m - 1 - k) (by omega)

end PublicLeviAndThicknessAPI

end Papers.arxiv_2511_07697
