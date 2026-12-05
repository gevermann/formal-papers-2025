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

public import Papers.arxiv_2511_07697.BlockingSets
public import PaperLib.Geometry.Incidence.GeneralizedQuadrangle.Basic

/-!
# Distance Traces and Perp-Geometry Blocking Sets

Formalization of Section 2.3 and Section 2.4 of `arXiv:2511.07697v1`, proved completely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2511_07697.exists_adj_disjoint_pointBall_of_card`
- `Papers.arxiv_2511_07697.isFamilyBlockingSet_pointSphere_sub_one`
- `Papers.arxiv_2511_07697.not_traceLines_without_card_symplecticTwo` (`W(2)` counterexample)
- `Papers.arxiv_2511_07697.subset_pointSphere_of_blocking_sub_one`
- `Papers.arxiv_2511_07697.distanceTraces_of_isXBlockingSet`
- `Papers.arxiv_2511_07697.isXBlockingSet_distTrace_two_of_isProjectivePoint`
- `Papers.arxiv_2511_07697.not_isPuncturedProjectivePoint`
- `Papers.arxiv_2511_07697.exists_isProjectivePoint_symplecticTwo`

## Formalization Notes

- Lemma `\label{traceLines}` (L519–531) omits `|C| = s + 1`, though L546 invokes `\label{exists0}`
  which requires it (`isFamilyBlockingSet_pointSphere_sub_one` adds `C.ncard = s + 1`;
  `not_traceLines_without_card_symplecticTwo` gives a `12`-point `W(2)` counterexample).
- Theorem `\label{distanceTraces}` (L600–603) omits `|T_{d,x,y}| ≤ s + 1` and the `d = 1` boundary
  case (`2m - 1 > 2m - 2`); `distanceTraces_of_isXBlockingSet` supplies both and `s < t → Odd d`.
- The perp-geometry definition (L626–635) writes `𝒫' = 𝒫₂(x)`, omitting `x` and making lines of
  `ℒ₁(x)` disjoint (`not_isPuncturedProjectivePoint`); using `𝒫_{≤ 2}(x)` (`PerpPoint`) repairs
  the definition (`exists_isProjectivePoint_symplecticTwo`).
-/

public section

namespace Papers.arxiv_2511_07697

open Configuration

/-! ### Section 1: Metric, Cycle, and Trace Cardinality Helpers -/

section DistanceTraceHelpers

variable {P L : Type*} [Membership P L]

private lemma dist_eq_of_edist_eq_coe {u v : P ⊕ L} {k : ℕ}
    (h : (leviGraph P L).edist u v = (k : ℕ∞)) : (leviGraph P L).dist u v = k := by
  have hreach := SimpleGraph.reachable_of_edist_ne_top (by rw [h]; exact ENat.natCast_ne_top k)
  rw [← hreach.coe_dist_eq_edist] at h; exact Nat.cast_injective h

private lemma isPath_of_length_eq_dist {u v : P ⊕ L} (w : (leviGraph P L).Walk u v)
    (hw : w.length = (leviGraph P L).dist u v) : w.IsPath := by
  classical
  rw [← SimpleGraph.Walk.bypass_eq_self_iff_isPath, ← SimpleGraph.Walk.length_le_bypass_length_iff,
    hw]; exact SimpleGraph.dist_le w.bypass

private lemma path_length_eq_dist_of_le_two_mul {m : ℕ}
    [IsWeakGeneralizedPolygon P L (2 * m)] {u w : P ⊕ L}
    {r : (leviGraph P L).Walk u w} (hr : r.IsPath) (hlen : r.length ≤ 2 * m) :
    r.length = (leviGraph P L).dist u w := by
  classical
  have hgirth := IsWeakGeneralizedPolygon.egirth_leviGraph (P := P) (L := L) (n := 2 * m)
  obtain ⟨s, hs, hslen⟩ := r.reachable.exists_path_of_dist
  have hle : (leviGraph P L).dist u w ≤ r.length := SimpleGraph.dist_le r
  by_contra hne; have hlt : s.length < r.length := by omega
  obtain ⟨_, -, -, c, hc, _⟩ :=
    hr.exists_isCycle_length_le_add_of_ne hs (fun h ↦ hlt.ne (congrArg _ h).symm)
  have hge : 2 * (2 * m) ≤ c.length := Nat.cast_le.mp (hgirth ▸ hc.egirth_le_length)
  omega

private lemma exists_adj_edist_sub_one {m : ℕ} [IsWeakGeneralizedPolygon P L (2 * m)]
    {u v : P ⊕ L} {k : ℕ} (hk : 1 ≤ k) (huv : (leviGraph P L).edist u v = (k : ℕ∞)) :
    ∃ y ∈ gammaSphere P L 1 u, (leviGraph P L).edist y v = ((k - 1 : ℕ) : ℕ∞) := by
  have hconn := IsWeakGeneralizedPolygon.connected_leviGraph (P := P) (L := L) (n := 2 * m)
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist u v
  rw [dist_eq_of_edist_eq_coe huv] at hw
  cases w with
  | nil => simp at hw; omega
  | @cons _ y _ hadj q =>
    have hqlen : q.length = k - 1 := by rw [SimpleGraph.Walk.length_cons] at hw; omega
    have hle := q.edist_le.trans (Nat.cast_le.mpr hqlen.le)
    have hge : ((k - 1 : ℕ) : ℕ∞) ≤ (leviGraph P L).edist y v := by
      have htri := (leviGraph P L).edist_triangle (u := u) (v := y) (w := v)
      rw [huv, SimpleGraph.edist_eq_one_iff_adj.mpr hadj] at htri
      obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hle (ENat.natCast_lt_top _)).ne
      rw [← hr] at htri ⊢
      have hk1 : k ≤ 1 + r := Nat.cast_le.mp (by simpa [Nat.cast_add] using htri)
      exact Nat.cast_le.mpr (by omega)
    exact ⟨y, by rw [gammaSphere_one, Set.mem_ofPred_eq]; exact hadj, le_antisymm hle hge⟩

private lemma ncard_gammaSphere_one_ge {s t : ℕ}
    [HasPolygonOrder P L s t] (hst : s ≤ t) (x : P ⊕ L) :
    s + 1 ≤ (gammaSphere P L 1 x).ncard := by
  rw [gammaSphere_one]; rcases x with p | l
  · rw [HasPolygonOrder.ncard_adj_leviGraph_inl (s := s) (t := t) p]; omega
  · rw [HasPolygonOrder.ncard_adj_leviGraph_inr (s := s) (t := t) l]

private lemma inl_of_even_mem_pointSphere {x : P ⊕ L} {d : ℕ} {p : P}
    (hd : Even d) (hp : p ∈ pointSphere P L (d : ℤ) x) : ∃ x₀ : P, x = Sum.inl x₀ := by
  rcases x with x₀ | l₀
  · exact ⟨x₀, rfl⟩
  · obtain ⟨j, hj⟩ := hd
    rw [pointSphere_inr_eq_empty_of_even (P := P) (L := L) l₀ ⟨(j : ℤ), by omega⟩] at hp
    exact False.elim (Set.notMem_empty p hp)

private lemma inr_of_odd_mem_pointSphere {x : P ⊕ L} {d : ℕ} {p : P}
    (hd : Odd d) (hp : p ∈ pointSphere P L (d : ℤ) x) : ∃ l₀ : L, x = Sum.inr l₀ := by
  rcases x with x₀ | l₀
  · obtain ⟨j, hj⟩ := hd
    rw [pointSphere_eq_empty_of_odd (P := P) (L := L) x₀ ⟨(j : ℤ), by omega⟩] at hp
    exact False.elim (Set.notMem_empty p hp)
  · exact ⟨l₀, rfl⟩

private lemma adj_parity {x y : P ⊕ L} (hxy : (leviGraph P L).Adj x y) :
    ((∃ p, x = Sum.inl p) → ∃ l, y = Sum.inr l) ∧
      ((∃ l, x = Sum.inr l) → ∃ p, y = Sum.inl p) := by
  rcases x with p | l <;> rcases y with q | m
  · exact False.elim (not_leviGraph_adj_inl_inl hxy)
  · exact ⟨fun _ ↦ ⟨m, rfl⟩, fun ⟨_, h⟩ ↦ False.elim (by cases h)⟩
  · exact ⟨fun ⟨_, h⟩ ↦ False.elim (by cases h), fun _ ↦ ⟨q, rfl⟩⟩
  · exact False.elim (not_leviGraph_adj_inr_inr hxy)

private lemma mod_add_cancel_of_lt {M a j₁ j₂ : ℕ} (hM : 0 < M) (hj₁ : j₁ < M) (hj₂ : j₂ < M)
    (heq : (a + j₁) % M = (a + j₂) % M) : j₁ = j₂ := by
  let x := a % M; have hx : x < M := Nat.mod_lt a hM
  have hm : ∀ j < M, (a + j) % M = if x + j < M then x + j else x + j - M := fun j hj ↦ by
    rw [show (a + j) % M = (x + j) % M by dsimp [x]; rw [Nat.add_mod, Nat.mod_eq_of_lt hj]]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hm j₁ hj₁, hm j₂ hj₂] at heq; split_ifs at heq <;> omega

private lemma exists_opposite_mem_distTrace_of_dist_eq {m : ℕ}
    [hW : IsWeakGeneralizedPolygon P L (2 * m)] {z₁ z₂ : P} {d : ℕ}
    (hd1 : 1 ≤ d) (hdm : d ≤ m)
    (hdist : (leviGraph P L).dist (Sum.inl z₁) (Sum.inl z₂) = 2 * d) :
    ∃ x y : P ⊕ L, IsOpposite P L (2 * m) x y ∧
      z₁ ∈ distTrace P L m d x y ∧ z₂ ∈ distTrace P L m d x y := by
  have hm2 : 2 ≤ m := IsWeakGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  have hconn := IsWeakGeneralizedPolygon.connected_leviGraph (P := P) (L := L) (n := 2 * m)
  obtain ⟨S, hS, hz₁, hz₂⟩ := hW.exists_polygon_containing (Sum.inl z₁) (Sum.inl z₂)
  obtain ⟨_, p, l, hp, hl, hinc, hS_eq⟩ := (isOrdinaryPolygonSubgeometry_def (2 * m) S).mp hS
  rw [hS_eq] at hz₁ hz₂
  simp only [Set.mem_union, Set.mem_range, Function.comp_apply, Sum.inl.injEq,
    reduceCtorEq, exists_false, or_false] at hz₁ hz₂
  obtain ⟨i₁, hi₁⟩ := hz₁; obtain ⟨i₂, hi₂⟩ := hz₂
  let N := 2 * m
  let cycStep : ℕ → P ⊕ L := fun r' ↦
    if hr' : r' < 2 * N then
      if r' % 2 = 0 then Sum.inl (p ⟨r' / 2, by omega⟩) else Sum.inr (l ⟨r' / 2, by omega⟩)
    else Sum.inl (p ⟨0, by omega⟩)
  let cyc : ℕ → P ⊕ L := fun r ↦ cycStep (r % (2 * N))
  have hcyc_per : ∀ r, cyc (r + 2 * N) = cyc r := fun r ↦ by simp [cyc]
  have hcyc_small : ∀ (r' : ℕ) (hr' : r' < 2 * N), cycStep r' =
      if r' % 2 = 0 then Sum.inl (p ⟨r' / 2, by dsimp [N] at hr'; omega⟩)
      else Sum.inr (l ⟨r' / 2, by dsimp [N] at hr'; omega⟩) :=
    fun r' hr' ↦ by simp only [cycStep, hr', ↓reduceDIte]
  have hcyc_even : ∀ i : Fin N, cyc (2 * i.val) = Sum.inl (p i) := fun i ↦ by
    have hlt : 2 * i.val < 2 * N := by omega
    dsimp [cyc]; rw [Nat.mod_eq_of_lt hlt, hcyc_small _ hlt]
    simp [Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < 2)]
  have hcyc_adj : ∀ r : ℕ, (leviGraph P L).Adj (cyc r) (cyc (r + 1)) := fun r ↦ by
    let r' := r % (2 * N)
    have hr' : r' < 2 * N := Nat.mod_lt r (by omega)
    have hr1 : (r + 1) % (2 * N) < 2 * N := Nat.mod_lt (r + 1) (by omega)
    have hr_mod : (r + 1) % (2 * N) = (r' + 1) % (2 * N) := by
      dsimp [r']; rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * N)]
    dsimp [cyc]; rw [hcyc_small r' hr', hcyc_small _ hr1]
    by_cases he : r' % 2 = 0
    · have hmod1 : (r + 1) % (2 * N) = r' + 1 := hr_mod.trans (Nat.mod_eq_of_lt (by omega))
      simp only [he, ↓reduceIte, hmod1, show (r' + 1) % 2 ≠ 0 by omega,
        show (r' + 1) / 2 = r' / 2 by omega]
      exact leviGraph_adj_inl_inr.mpr (hinc ⟨r' / 2, by omega⟩).1
    · by_cases hlt1 : r' + 1 < 2 * N
      · have hmod1 : (r + 1) % (2 * N) = r' + 1 := hr_mod.trans (Nat.mod_eq_of_lt hlt1)
        simp only [he, ↓reduceIte, hmod1, show (r' + 1) % 2 = 0 by omega,
          show (r' + 1) / 2 = r' / 2 + 1 by omega]
        have hidx : (⟨(r' / 2 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
            ⟨r' / 2 + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
        exact leviGraph_adj_inr_inl.mpr (hidx ▸ (hinc ⟨r' / 2, by omega⟩).2)
      · have hr'_top : r' = 2 * N - 1 := by omega
        have hmod1 : (r + 1) % (2 * N) = 0 := by
          rw [hr_mod, hr'_top, Nat.sub_add_cancel (by omega), Nat.mod_self]
        simp only [he, ↓reduceIte, hmod1, Nat.zero_mod, Nat.zero_div]
        have hidx : (⟨(N - 1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
            ⟨0, by omega⟩ :=
          Fin.ext (by dsimp [N]; rw [Nat.sub_add_cancel (by omega), Nat.mod_self])
        simpa [show r' / 2 = N - 1 by omega] using
          leviGraph_adj_inr_inl.mpr (hidx ▸ (hinc ⟨N - 1, by omega⟩).2)
  have hcyc_inj_small : ∀ u v : ℕ, u < 2 * N → v < 2 * N → cyc u = cyc v → u = v := by
    intro u v hu hv heq; dsimp [cyc] at heq
    rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv, hcyc_small u hu, hcyc_small v hv] at heq
    by_cases eu : u % 2 = 0 <;> by_cases ev : v % 2 = 0
    · simp only [eu, ev, ↓reduceIte, Sum.inl.injEq] at heq
      have hidx := congrArg Fin.val (hp heq); simp only at hidx; omega
    · simp [eu, ev] at heq
    · simp [eu, ev] at heq
    · simp only [eu, ev, ↓reduceIte, Sum.inr.injEq] at heq
      have hidx := congrArg Fin.val (hl heq); simp only at hidx; omega
  have hcyc_inj : ∀ a j₁ j₂ : ℕ, j₁ < 2 * N → j₂ < 2 * N →
      cyc (a + j₁) = cyc (a + j₂) → j₁ = j₂ := fun a j₁ j₂ hj₁ hj₂ heq ↦ by
    have h1 : cyc ((a + j₁) % (2 * N)) = cyc ((a + j₂) % (2 * N)) := by simpa [cyc] using heq
    exact mod_add_cancel_of_lt (by omega) hj₁ hj₂
      (hcyc_inj_small _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1)
  have hedist_le_N : ∀ a k : ℕ, k ≤ N →
      (leviGraph P L).edist (cyc a) (cyc (a + k)) = (k : ℕ∞) := fun a k hk ↦ by
    have hrec : ∀ k' : ℕ, k' < 2 * N → ∃ w : (leviGraph P L).Walk (cyc a) (cyc (a + k')),
        w.IsPath ∧ w.length = k' ∧ ∀ u ∈ w.support, ∃ j ≤ k', u = cyc (a + j) := by
      intro k'; induction k' with
      | zero =>
        intro _; refine ⟨.nil, SimpleGraph.Walk.IsPath.nil, rfl, fun u hu ↦ ?_⟩
        rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu; exact ⟨0, le_rfl, hu⟩
      | succ k' ih =>
        intro hk'; obtain ⟨w, hw_path, hw_len, hw_sup⟩ := ih (by omega)
        have hadj : (leviGraph P L).Adj (cyc (a + k')) (cyc (a + (k' + 1))) := by
          simpa [Nat.add_assoc] using hcyc_adj (a + k')
        have hnot : cyc (a + (k' + 1)) ∉ w.support := fun hmem ↦ by
          obtain ⟨j, _, hj_eq⟩ := hw_sup _ hmem
          have := hcyc_inj a (k' + 1) j (by omega) (by omega) hj_eq; omega
        refine ⟨w.concat hadj, hw_path.concat hnot hadj, by simp [hw_len], fun u hu ↦ ?_⟩
        simp only [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu_w | rfl
        · obtain ⟨j, hjk, hj_eq⟩ := hw_sup u hu_w; exact ⟨j, by omega, hj_eq⟩
        · exact ⟨k' + 1, le_rfl, rfl⟩
    obtain ⟨w, hw_path, hw_len, -⟩ := hrec k (by omega)
    rw [← (hconn _ _).coe_dist_eq_edist,
      ← path_length_eq_dist_of_le_two_mul hw_path (by rw [hw_len]; exact hk), hw_len]
  let delta := (i₂.val + N - i₁.val) % N; have hdelta_lt : delta < N := Nat.mod_lt _ (by omega)
  have hcyc_z1 : cyc (2 * i₁.val) = Sum.inl z₁ := by rw [hcyc_even, hi₁]
  have hcyc_z2 : cyc (2 * i₁.val + 2 * delta) = Sum.inl z₂ := by
    have hdelta_eq : (i₁.val + delta) % N = i₂.val := by
      dsimp [delta]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i₁.val + (i₂.val + N - i₁.val) = i₂.val + 1 * N by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i₂.isLt]
    have hmod_eq : (2 * i₁.val + 2 * delta) % (2 * N) = 2 * i₂.val := by
      rw [← mul_add, Nat.mul_mod_mul_left, hdelta_eq]
    rw [show cyc (2 * i₁.val + 2 * delta) = cyc ((2 * i₁.val + 2 * delta) % (2 * N)) by simp [cyc],
      hmod_eq, hcyc_even, hi₂]
  have ha_ex : ∃ a : ℕ, (cyc a = Sum.inl z₁ ∧ cyc (a + 2 * d) = Sum.inl z₂) ∨
      (cyc a = Sum.inl z₂ ∧ cyc (a + 2 * d) = Sum.inl z₁) := by
    by_cases hle : 2 * delta ≤ N
    · have hed := hedist_le_N (2 * i₁.val) (2 * delta) hle
      rw [hcyc_z1, hcyc_z2, ← (hconn _ _).coe_dist_eq_edist, hdist] at hed
      exact ⟨2 * i₁.val, Or.inl ⟨hcyc_z1, (Nat.cast_injective hed) ▸ hcyc_z2⟩⟩
    · have hed : (leviGraph P L).edist (Sum.inl z₁) (Sum.inl z₂) =
          ((2 * N - 2 * delta : ℕ) : ℕ∞) := by
        rw [← hcyc_z1, ← hcyc_z2, (leviGraph P L).edist_comm, ← hcyc_per (2 * i₁.val),
          show 2 * i₁.val + 2 * N = (2 * i₁.val + 2 * delta) + (2 * N - 2 * delta) by omega]
        exact hedist_le_N _ _ (by omega)
      rw [← (hconn _ _).coe_dist_eq_edist, hdist] at hed
      have hd_eq : 2 * d = 2 * N - 2 * delta := Nat.cast_injective hed
      refine ⟨2 * i₁.val + 2 * delta, Or.inr ⟨hcyc_z2, ?_⟩⟩
      rw [show 2 * i₁.val + 2 * delta + 2 * d = 2 * i₁.val + 2 * N by omega, hcyc_per, hcyc_z1]
  obtain ⟨a, ha⟩ := ha_ex; let x := cyc (a + d); let y := cyc (a + d + N)
  have hopp : IsOpposite P L (2 * m) x y := isOpposite_iff.mpr (hedist_le_N (a + d) N le_rfl)
  have hz_trace : ∀ {u : P}, (Sum.inl u = cyc a ∨ Sum.inl u = cyc (a + 2 * d)) →
      u ∈ distTrace P L m d x y := fun {u} hu ↦ by
    rw [mem_distTrace_iff, mem_pointSphere_iff, mem_pointSphere_iff]
    refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
    · rw [Int.toNat_natCast]; rcases hu with hu | hu <;> rw [hu]
      · rw [(leviGraph P L).edist_comm]; exact hedist_le_N a d (by omega)
      · rw [show a + 2 * d = (a + d) + d by omega]; exact hedist_le_N (a + d) d (by omega)
    · rw [show (2 * (m : ℤ) - (d : ℤ)).toNat = N - d by omega]
      rcases hu with hu | hu <;> rw [hu]
      · rw [← hcyc_per a, show a + 2 * N = (a + d + N) + (N - d) by omega]
        exact hedist_le_N (a + d + N) (N - d) (by omega)
      · rw [(leviGraph P L).edist_comm, show y = cyc ((a + 2 * d) + (N - d)) by
            dsimp [y]; rw [show a + 2 * d + (N - d) = a + d + N by omega]]
        exact hedist_le_N (a + 2 * d) (N - d) (by omega)
  rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨x, y, hopp, hz_trace (Or.inl h1.symm), hz_trace (Or.inr h2.symm)⟩
  · exact ⟨x, y, hopp, hz_trace (Or.inr h2.symm), hz_trace (Or.inl h1.symm)⟩

private lemma ncard_distTrace_le_gammaSphere_one {m d : ℕ}
    [IsWeakGeneralizedPolygon P L (2 * m)] {x y : P ⊕ L}
    (hopp : IsOpposite P L (2 * m) x y) (hd1 : 1 ≤ d) (hdm : d ≤ m)
    [Finite (gammaSphere P L 1 x)] :
    (distTrace P L m d x y).ncard ≤ (gammaSphere P L 1 x).ncard := by
  classical
  have hm2 : 2 ≤ m := IsWeakGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  have hconn := IsWeakGeneralizedPolygon.connected_leviGraph (P := P) (L := L) (n := 2 * m)
  have hgirth := IsWeakGeneralizedPolygon.egirth_leviGraph (P := P) (L := L) (n := 2 * m)
  have hxy_ed : (leviGraph P L).edist x y = (2 * m : ℕ) := isOpposite_iff.mp hopp
  have hex_path : ∀ p : ↥(distTrace P L m d x y),
      ∃ z : ↥(gammaSphere P L 1 x), ∃ q : (leviGraph P L).Walk z.1 y,
        q.length = 2 * m - 1 ∧ q.getVert (d - 1) = Sum.inl p.1 := by
    rintro ⟨p, hp⟩; rw [mem_distTrace_iff, mem_pointSphere_iff, mem_pointSphere_iff] at hp
    have hed1 : (leviGraph P L).edist x (Sum.inl p) = (d : ℕ∞) := by
      simpa [Int.toNat_natCast] using hp.1.2
    have hed2 : (leviGraph P L).edist (Sum.inl p) y = ((2 * m - d : ℕ) : ℕ∞) := by
      rw [(leviGraph P L).edist_comm]
      simpa [show (2 * (m : ℤ) - (d : ℤ)).toNat = 2 * m - d by omega] using hp.2.2
    obtain ⟨w₁, hw₁⟩ := hconn.exists_walk_length_eq_dist x (Sum.inl p)
    have hw₁_len := hw₁.trans (dist_eq_of_edist_eq_coe hed1)
    obtain ⟨w₂, hw₂⟩ := hconn.exists_walk_length_eq_dist (Sum.inl p) y
    have hw₂_len := hw₂.trans (dist_eq_of_edist_eq_coe hed2)
    let z := w₁.getVert 1
    have hz_mem : z ∈ gammaSphere P L 1 x := by
      rw [gammaSphere_one, Set.mem_ofPred_eq]
      simpa [z] using w₁.adj_getVert_succ (by omega : 0 < w₁.length)
    have hdrop_len : (w₁.drop 1).length = d - 1 := by rw [SimpleGraph.Walk.drop_length, hw₁_len]
    let q : (leviGraph P L).Walk z y := (w₁.drop 1).append w₂
    refine ⟨⟨z, hz_mem⟩, q,
      (by simp only [q, SimpleGraph.Walk.length_append, hdrop_len, hw₂_len]; omega), ?_⟩
    dsimp [q]; rw [SimpleGraph.Walk.getVert_append']; split_ifs with hle
    · rw [show d - 1 = (w₁.drop 1).length from hdrop_len.symm, SimpleGraph.Walk.getVert_length]
    · omega
  let f : ↥(distTrace P L m d x y) → ↥(gammaSphere P L 1 x) := fun p ↦ Classical.choose (hex_path p)
  have hf_inj : Function.Injective f := fun p₁ p₂ hfeq ↦ by
    obtain ⟨q₁, hq₁_len, hq₁_get⟩ := Classical.choose_spec (hex_path p₁)
    obtain ⟨q₂, hq₂_len, hq₂_get⟩ := Classical.choose_spec (hex_path p₂)
    let z := f p₁
    let q₂' : (leviGraph P L).Walk z.1 y := q₂.copy (congrArg Subtype.val hfeq.symm) rfl
    have hz_dist : (leviGraph P L).dist z.1 y = 2 * m - 1 := by
      have hed_le := q₁.edist_le.trans (Nat.cast_le.mpr hq₁_len.le)
      have hed_ge : ((2 * m - 1 : ℕ) : ℕ∞) ≤ (leviGraph P L).edist z.1 y := by
        have htri := (leviGraph P L).edist_triangle (u := x) (v := z.1) (w := y)
        have hxz : (leviGraph P L).edist x z.1 = 1 :=
          SimpleGraph.edist_eq_one_iff_adj.mpr (by simpa [gammaSphere_one] using z.2)
        rw [hxy_ed, hxz] at htri
        obtain ⟨r, hr⟩ :=
          ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hed_le (ENat.natCast_lt_top _)).ne
        rw [← hr] at htri ⊢
        have hle : 2 * m ≤ 1 + r := by norm_cast at htri
        exact Nat.cast_le.mpr (by omega)
      exact dist_eq_of_edist_eq_coe (le_antisymm hed_le hed_ge)
    have hq_eq : q₁ = q₂' := by
      by_contra hne
      have hp₁ := isPath_of_length_eq_dist q₁ (hq₁_len.trans hz_dist.symm)
      have hp₂ := isPath_of_length_eq_dist q₂' (by simp [q₂', hq₂_len, hz_dist])
      obtain ⟨_, -, -, c, hc, hc_len⟩ := hp₁.exists_isCycle_length_le_add_of_ne hp₂ hne
      have hge : 2 * (2 * m) ≤ c.length := Nat.cast_le.mp (hgirth ▸ hc.egirth_le_length)
      simp only [q₂', SimpleGraph.Walk.length_copy, hq₁_len, hq₂_len] at hc_len; omega
    have hget := congrArg (·.getVert (d - 1)) hq_eq
    rw [hq₁_get, show q₂'.getVert (d - 1) = q₂.getVert (d - 1) by simp [q₂'], hq₂_get] at hget
    exact Subtype.ext (Sum.inl.inj hget)
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_le_card_of_injective f hf_inj

end DistanceTraceHelpers

/-! ### Section 2: Characterisation of Minimum-Size `𝒳`-Blocking Sets -/

section Characterisation

variable {P L : Type*} [Membership P L] {m s t : ℕ}

/-- Lemma `\label{exists0}` (`main.tex`, lines 498–516): under `s ≤ t`, if `C` has cardinality
`s + 1`, `1 ≤ d ≤ 2 * m - 2`, `𝒫_{≤ d - 1}(x) ∩ C = ∅`, and some `y ∈ Γ₁(x)` has at least `2`
points of `C` in `𝒫_{≤ d}(y)`, then some `z ∈ Γ₁(x)` has `𝒫_{≤ d}(z) ∩ C = ∅`. -/
theorem exists_adj_disjoint_pointBall_of_card [IsWeakGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] (hst : s ≤ t) {C : Set P} (hC : C.ncard = s + 1)
    (x : P ⊕ L) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * m - 2)
    (hdisj : pointBall P L ((d : ℤ) - 1) x ∩ C = ∅)
    (hy : ∃ y ∈ gammaSphere P L 1 x, 2 ≤ (pointBall P L d y ∩ C).ncard) :
    ∃ z ∈ gammaSphere P L 1 x, pointBall P L d z ∩ C = ∅ := by
  classical
  have : Finite P := finite_points_of_weak (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  obtain ⟨y, hy_mem, hy_card⟩ := hy
  by_contra hnone; push Not at hnone
  have hex : ∀ z : ↥(gammaSphere P L 1 x \ {y}), ∃ p : P, p ∈ pointBall P L d z.1 ∩ C :=
    fun z ↦ hnone z.1 z.2.1
  let A := pointBall P L d y ∩ C; have hA : 2 ≤ A.ncard := hy_card
  let f : ↥(gammaSphere P L 1 x \ {y}) → ↥(C \ A) := fun z ↦ by
    refine ⟨Classical.choose (hex z), (Classical.choose_spec (hex z)).2, fun hpA ↦ ?_⟩
    have hp := Classical.choose_spec (hex z)
    have hinter := pointBall_inter_pointBall_of_mem_gammaSphere_one (P := P) (L := L) (m := m)
      z.2.1 hy_mem z.2.2 ⟨hd1, hd2⟩
    have hp_both : Classical.choose (hex z) ∈ pointBall P L d z.1 ∩ pointBall P L d y :=
      ⟨hp.1, hpA.1⟩
    rw [← hinter] at hp_both; exact Set.eq_empty_iff_forall_notMem.mp hdisj _ ⟨hp_both, hp.2⟩
  have hf_inj : Function.Injective f := fun z₁ z₂ hfeq ↦ by
    by_contra hne
    have h1 := Classical.choose_spec (hex z₁); have h2 := Classical.choose_spec (hex z₂)
    have hp_eq : Classical.choose (hex z₁) = Classical.choose (hex z₂) := congrArg Subtype.val hfeq
    have hinter := pointBall_inter_pointBall_of_mem_gammaSphere_one (P := P) (L := L) (m := m)
      z₁.2.1 z₂.2.1 (fun h ↦ hne (Subtype.ext h)) ⟨hd1, hd2⟩
    have hp_both : Classical.choose (hex z₁) ∈ pointBall P L d z₁.1 ∩ pointBall P L d z₂.1 :=
      ⟨h1.1, hp_eq ▸ h2.1⟩
    rw [← hinter] at hp_both; exact Set.eq_empty_iff_forall_notMem.mp hdisj _ ⟨hp_both, h1.2⟩
  have hle_card : (gammaSphere P L 1 x \ {y}).ncard ≤ (C \ A).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_le_card_of_injective f hf_inj
  have hsrc : (gammaSphere P L 1 x \ {y}).ncard = (gammaSphere P L 1 x).ncard - 1 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hy_mem), Set.ncard_singleton]
  have htgt : (C \ A).ncard + A.ncard = C.ncard := by
    have hsub : A ⊆ C := Set.inter_subset_right
    have := Set.ncard_sdiff hsub; have := Set.ncard_le_ncard hsub (Set.toFinite C); omega
  have hsrc_ge := ncard_gammaSphere_one_ge (P := P) (L := L) (s := s) (t := t) hst x
  omega

/-- Repaired Lemma `\label{traceLines}` (`main.tex`, lines 519–549): under `s ≤ t`, if `C` is
an `𝒳`-blocking set of cardinality `s + 1`, `1 ≤ d ≤ 2 * m - 2`, `2 ≤ (𝒫_d(x) ∩ C).ncard`, and
`𝒫_{≤ d - 1}(x) ∩ C = ∅`, then `C` blocks `{𝒫_{d - 1}(y) | y ∈ Γ₁(x)}`. -/
theorem isFamilyBlockingSet_pointSphere_sub_one [IsWeakGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] (hst : s ≤ t) {C : Set P} (hC : IsXBlockingSet P L m C)
    (hC_card : C.ncard = s + 1) {x : P ⊕ L} {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * m - 2)
    (h2 : 2 ≤ (pointSphere P L d x ∩ C).ncard)
    (hdisj : pointBall P L ((d : ℤ) - 1) x ∩ C = ∅) :
    IsFamilyBlockingSet
      {S : Set P | ∃ y ∈ gammaSphere P L 1 x, S = pointSphere P L ((d : ℤ) - 1) y} C := by
  classical
  have hm2 : 2 ≤ m := IsWeakGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  have : Finite P := finite_points_of_weak (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have hconn := IsWeakGeneralizedPolygon.connected_leviGraph (P := P) (L := L) (n := 2 * m)
  rw [isFamilyBlockingSet_iff]; rintro S ⟨y, hy, rfl⟩; by_contra hnone
  have hy_disj : pointSphere P L ((d : ℤ) - 1) y ∩ C = ∅ := by
    rw [Set.inter_comm]; exact Set.not_nonempty_iff_eq_empty.mp hnone
  obtain ⟨p₀, hp₀, -⟩ :=
    Set.nonempty_of_ncard_ne_zero (by omega : (pointSphere P L d x ∩ C).ncard ≠ 0)
  have hy_adj : (leviGraph P L).Adj x y := by simpa [gammaSphere_one] using hy
  have hy_par : (Even (d - 1) → ∃ v : P, y = Sum.inl v) ∧
      (Odd (d - 1) → ∃ l : L, y = Sum.inr l) := by
    refine ⟨fun ⟨j, _⟩ ↦ ?_, fun ⟨j, _⟩ ↦ ?_⟩
    · obtain ⟨l₀, rfl⟩ := inr_of_odd_mem_pointSphere ⟨j, by omega⟩ hp₀
      exact (adj_parity hy_adj).2 ⟨l₀, rfl⟩
    · obtain ⟨p₁, rfl⟩ := inl_of_even_mem_pointSphere ⟨j + 1, by omega⟩ hp₀
      exact (adj_parity hy_adj).1 ⟨p₁, rfl⟩
  have hclaim : ∀ k : ℕ, d - 1 ≤ k → k ≤ 2 * m - 2 →
      ∃ z : P ⊕ L, (leviGraph P L).edist y z ≤ ((k - (d - 1) : ℕ) : ℕ∞) ∧
        (Even k → ∃ v : P, z = Sum.inl v) ∧ (Odd k → ∃ l : L, z = Sum.inr l) ∧
        pointBall P L k z ∩ C = ∅ := by
    intro k hk_ge
    induction k, hk_ge using Nat.le_induction with
    | base =>
      intro _; refine ⟨y, by simp, hy_par.1, hy_par.2, ?_⟩
      ext p; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hpB hpC; rw [mem_pointBall_iff, Int.toNat_natCast] at hpB
      rcases eq_or_lt_of_le hpB.2 with hed_eq | hed_lt
      · refine Set.eq_empty_iff_forall_notMem.mp hy_disj p ⟨?_, hpC⟩
        rw [mem_pointSphere_iff]
        exact ⟨by omega, by rwa [show ((d : ℤ) - 1).toNat = d - 1 by omega]⟩
      · have hd2' : 2 ≤ d := by
          by_contra hlt; rw [show d = 1 by omega] at hed_lt; simp at hed_lt
        have hed_le : (leviGraph P L).edist y (Sum.inl p) ≤ ((d - 2 : ℕ) : ℕ∞) := by
          obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (hed_lt.trans_le le_top).ne
          rw [← hr] at hed_lt ⊢; exact Nat.cast_le.mpr (by have := Nat.cast_lt.mp hed_lt; omega)
        have hxp_le : (leviGraph P L).edist x (Sum.inl p) ≤ ((d - 1 : ℕ) : ℕ∞) :=
          (leviGraph P L).edist_triangle.trans ((add_le_add
            (SimpleGraph.edist_eq_one_iff_adj.mpr hy_adj).le hed_le).trans (by norm_cast; omega))
        refine Set.eq_empty_iff_forall_notMem.mp hdisj p ⟨?_, hpC⟩
        rw [mem_pointBall_iff]; exact ⟨by omega, by rwa [show ((d : ℤ) - 1).toNat = d - 1 by omega]⟩
    | succ k hk ih =>
      intro hk_le; obtain ⟨z, hyz, hz_ev, hz_od, hz_disj⟩ := ih (by omega)
      have hex_y' : ∃ y' ∈ gammaSphere P L 1 z, 2 ≤ (pointBall P L (k + 1 : ℕ) y' ∩ C).ncard := by
        by_cases hzy : z = y
        · subst hzy
          refine ⟨x, by simpa [gammaSphere_one] using hy_adj.symm,
            h2.trans (Set.ncard_le_ncard ?_ (Set.toFinite _))⟩
          intro p ⟨hpS, hpC⟩; rw [mem_pointSphere_iff, Int.toNat_natCast] at hpS
          refine ⟨?_, hpC⟩; rw [mem_pointBall_iff, Int.toNat_natCast]
          exact ⟨by positivity, hpS.2 ▸ Nat.cast_le.mpr (by omega)⟩
        · have hdist_pos : 1 ≤ (leviGraph P L).dist z y := by
            by_contra h0; exact hzy ((hconn z y).dist_eq_zero_iff.mp (by omega))
          have hzy_ed := ((hconn z y).coe_dist_eq_edist).symm
          obtain ⟨y', hy'_mem, hy'_ed⟩ := exists_adj_edist_sub_one (m := m) hdist_pos hzy_ed
          have hdist_le : (leviGraph P L).dist z y ≤ k - (d - 1) := by
            rw [← Nat.cast_le (α := ℕ∞), ← hzy_ed, (leviGraph P L).edist_comm]; exact hyz
          have hyx_ed : (leviGraph P L).edist y x = 1 :=
            SimpleGraph.edist_eq_one_iff_adj.mpr hy_adj.symm
          refine ⟨y', hy'_mem, h2.trans (Set.ncard_le_ncard ?_ (Set.toFinite _))⟩
          intro p ⟨hpS, hpC⟩; rw [mem_pointSphere_iff, Int.toNat_natCast] at hpS
          refine ⟨?_, hpC⟩; rw [mem_pointBall_iff, Int.toNat_natCast]; refine ⟨by positivity, ?_⟩
          refine ((leviGraph P L).edist_triangle (v := y)).trans
            ((add_le_add le_rfl ((leviGraph P L).edist_triangle (v := x))).trans ?_)
          rw [hy'_ed, hyx_ed, hpS.2]; norm_cast; omega
      have hz_disj' : pointBall P L (((k + 1 : ℕ) : ℤ) - 1) z ∩ C = ∅ := by
        simpa [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega] using hz_disj
      obtain ⟨z', hz'_mem, hz'_disj⟩ := exists_adj_disjoint_pointBall_of_card (P := P) (L := L)
        (m := m) (s := s) (t := t) hst hC_card z (by omega) hk_le hz_disj' hex_y'
      have hz'_adj : (leviGraph P L).Adj z z' := by simpa [gammaSphere_one] using hz'_mem
      have hyz' : (leviGraph P L).edist y z' ≤ (((k + 1) - (d - 1) : ℕ) : ℕ∞) :=
        (leviGraph P L).edist_triangle.trans ((add_le_add hyz
          (SimpleGraph.edist_eq_one_iff_adj.mpr hz'_adj).le).trans (by norm_cast; omega))
      exact ⟨z', hyz', fun ⟨j, _⟩ ↦ (adj_parity hz'_adj).2 (hz_od ⟨j - 1, by omega⟩),
        fun ⟨j, _⟩ ↦ (adj_parity hz'_adj).1 (hz_ev ⟨j, by omega⟩), hz'_disj⟩
  obtain ⟨z, -, hz_ev, -, hz_disj⟩ := hclaim (2 * m - 2) (by omega) le_rfl
  obtain ⟨v, rfl⟩ := hz_ev ⟨m - 1, by omega⟩
  have hne := isXBlockingSet_iff.mp hC v
  rw [show ((2 * m - 2 : ℕ) : ℤ) = 2 * (m : ℤ) - 2 by omega] at hz_disj
  rw [Set.inter_comm, hz_disj] at hne; exact Set.not_nonempty_empty hne

/-- Lemma `\label{pointsAtDist}` (`main.tex`, lines 551–570): under `s ≤ t`, if `C` has
cardinality `s + 1`, `1 ≤ d ≤ 2 * m - 2`, `𝒫_{≤ d - 2}(x) ∩ C = ∅`, and `C` meets
`𝒫_{d - 1}(y)` for every `y ∈ Γ₁(x)`, then `C ⊆ 𝒫_d(x)`, and if `x` is a point then `s = t`. -/
theorem subset_pointSphere_of_blocking_sub_one [IsWeakGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] (hst : s ≤ t) {C : Set P} (hC_card : C.ncard = s + 1)
    {x : P ⊕ L} {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * m - 2)
    (hdisj : pointBall P L ((d : ℤ) - 2) x ∩ C = ∅)
    (hY : ∀ y ∈ gammaSphere P L 1 x, (C ∩ pointSphere P L ((d : ℤ) - 1) y).Nonempty) :
    C ⊆ pointSphere P L d x ∧ (∀ p : P, x = Sum.inl p → s = t) := by
  classical
  have : Finite P := finite_points_of_weak (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have : Finite L := finite_lines_of_weak (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have hconn := IsWeakGeneralizedPolygon.connected_leviGraph (P := P) (L := L) (n := 2 * m)
  have hex : ∀ y : ↥(gammaSphere P L 1 x), ∃ p : P, p ∈ C ∧ p ∈ pointSphere P L ((d : ℤ) - 1) y.1 :=
    fun y ↦ Set.nonempty_def.mp (hY y.1 y.2)
  let f : ↥(gammaSphere P L 1 x) → ↥C := fun y ↦
    ⟨Classical.choose (hex y), (Classical.choose_spec (hex y)).1⟩
  have hf_inj : Function.Injective f := fun y₁ y₂ hfeq ↦ by
    by_contra hne
    let p := Classical.choose (hex y₁)
    have hpC : p ∈ C := (Classical.choose_spec (hex y₁)).1
    have hp₁ : p ∈ pointSphere P L ((d : ℤ) - 1) y₁.1 := (Classical.choose_spec (hex y₁)).2
    have hp_eq : Classical.choose (hex y₁) = Classical.choose (hex y₂) := congrArg Subtype.val hfeq
    have hp₂ : p ∈ pointSphere P L ((d : ℤ) - 1) y₂.1 := by
      dsimp [p]; rw [hp_eq]; exact (Classical.choose_spec (hex y₂)).2
    by_cases hd_eq1 : d = 1
    · rw [hd_eq1] at hp₁ hp₂
      simp only [Int.natCast_one, sub_self, mem_pointSphere_iff, le_refl, Int.toNat_zero,
        Nat.cast_zero, SimpleGraph.edist_eq_zero_iff, true_and] at hp₁ hp₂
      exact hne (Subtype.ext (hp₁.trans hp₂.symm))
    · have hinter := pointBall_inter_pointBall_of_mem_gammaSphere_one (P := P) (L := L) (m := m)
        (d := d - 1) y₁.2 y₂.2 (fun h ↦ hne (Subtype.ext h)) ⟨by omega, by omega⟩
      have hcast : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
      have hp_both : p ∈ pointBall P L (d - 1 : ℕ) y₁.1 ∩ pointBall P L (d - 1 : ℕ) y₂.1 :=
        ⟨hcast ▸ pointSphere_subset_pointBall _ _ hp₁, hcast ▸ pointSphere_subset_pointBall _ _ hp₂⟩
      rw [← hinter, show ((d - 1 : ℕ) : ℤ) - 1 = (d : ℤ) - 2 by omega] at hp_both
      exact Set.eq_empty_iff_forall_notMem.mp hdisj p ⟨hp_both, hpC⟩
  have hle_card : (gammaSphere P L 1 x).ncard ≤ C.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_le_card_of_injective f hf_inj
  have hst_eq : ∀ p : P, x = Sum.inl p → s = t := fun p hx ↦ by
    rw [hx, gammaSphere_one, HasPolygonOrder.ncard_adj_leviGraph_inl (s := s) (t := t) p,
      hC_card] at hle_card; omega
  have hge_card := ncard_gammaSphere_one_ge (P := P) (L := L) (s := s) (t := t) hst x
  have hcard_eq : (gammaSphere P L 1 x).ncard = C.ncard := le_antisymm hle_card (hC_card ▸ hge_card)
  cases nonempty_fintype ↥(gammaSphere P L 1 x); cases nonempty_fintype ↥C
  have hf_surj : Function.Surjective f := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj,
    by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Nat.card_coe_set_eq, hcard_eq]⟩).2
  refine ⟨fun p hpC ↦ ?_, hst_eq⟩
  obtain ⟨y, hy_eq⟩ := hf_surj ⟨p, hpC⟩
  have hp_eq : Classical.choose (hex y) = p := congrArg Subtype.val hy_eq
  have hp_spec : p ∈ pointSphere P L ((d : ℤ) - 1) y.1 := hp_eq ▸ (Classical.choose_spec (hex y)).2
  rw [mem_pointSphere_iff, show ((d : ℤ) - 1).toNat = d - 1 by omega] at hp_spec
  have hy_adj : (leviGraph P L).Adj x y.1 := by simpa [gammaSphere_one] using y.2
  have hxy_ed : (leviGraph P L).edist x y.1 = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hy_adj
  rw [mem_pointSphere_iff, Int.toNat_natCast]; refine ⟨by positivity, ?_⟩
  by_cases hd_eq1 : d = 1
  · subst hd_eq1
    simp only [Nat.sub_self, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff] at hp_spec
    rw [← hp_spec.2, Nat.cast_one]; exact hxy_ed
  · have hed_le : (leviGraph P L).edist x (Sum.inl p) ≤ (d : ℕ∞) :=
      (leviGraph P L).edist_triangle.trans
        ((add_le_add hxy_ed.le hp_spec.2.le).trans (by norm_cast; omega))
    have hdist_le : (leviGraph P L).dist x (Sum.inl p) ≤ d := by
      rw [← (hconn x (Sum.inl p)).coe_dist_eq_edist, Nat.cast_le] at hed_le; exact hed_le
    have hdist_gt : d - 2 < (leviGraph P L).dist x (Sum.inl p) := by
      by_contra hle; refine Set.eq_empty_iff_forall_notMem.mp hdisj p ⟨?_, hpC⟩
      rw [mem_pointBall_iff]; refine ⟨by omega, ?_⟩
      rw [show ((d : ℤ) - 2).toNat = d - 2 by omega, ← (hconn _ _).coe_dist_eq_edist]
      exact Nat.cast_le.mpr (by omega)
    have hdist_yp := dist_eq_of_edist_eq_coe hp_spec.2
    have hdist_ne : (leviGraph P L).dist x (Sum.inl p) ≠ d - 1 := fun heq ↦ by
      have hed_yp : (leviGraph P L).edist y.1 (Sum.inl p) < ⊤ :=
        hp_spec.2 ▸ ENat.natCast_lt_top _
      have hed_xp : (leviGraph P L).edist x (Sum.inl p) < ⊤ :=
        lt_of_le_of_lt hed_le (ENat.natCast_lt_top d)
      rcases x with x₀ | l₀ <;> rcases y' : y.1 with q | l
      · exact not_leviGraph_adj_inl_inl (y' ▸ hy_adj)
      · have hev := even_dist_leviGraph_inl_inl (P := P) (L := L) hed_xp
        have hodd := odd_dist_leviGraph_inr_inl (P := P) (L := L) (l := l) (p := p) (y' ▸ hed_yp)
        rw [← y', hdist_yp] at hodd; rw [heq] at hev; exact Nat.not_odd_iff_even.mpr hev hodd
      · have hodd := odd_dist_leviGraph_inr_inl (P := P) (L := L) hed_xp
        have hev := even_dist_leviGraph_inl_inl (P := P) (L := L) (p₁ := q) (p₂ := p) (y' ▸ hed_yp)
        rw [← y', hdist_yp] at hev; rw [heq] at hodd; exact Nat.not_odd_iff_even.mpr hev hodd
      · exact not_leviGraph_adj_inr_inr (y' ▸ hy_adj)
    rw [← (hconn x (Sum.inl p)).coe_dist_eq_edist,
      show (leviGraph P L).dist x (Sum.inl p) = d by omega]

private lemma subset_pointSphere_of_disj_pair [IsWeakGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] (hst : s ≤ t) {C : Set P} (hC : IsXBlockingSet P L m C)
    (hC_card : C.ncard = s + 1) {x : P ⊕ L} {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * m - 2)
    {z₁ z₂ : P} (hz_ne : z₁ ≠ z₂) (hz₁C : z₁ ∈ C) (hz₂C : z₂ ∈ C)
    (hz₁_sp : z₁ ∈ pointSphere P L (d : ℤ) x) (hz₂_sp : z₂ ∈ pointSphere P L (d : ℤ) x)
    (hdisj : pointBall P L ((d : ℤ) - 1) x ∩ C = ∅) :
    C ⊆ pointSphere P L d x ∧ (∀ p : P, x = Sum.inl p → s = t) := by
  classical
  have : Finite P := finite_points_of_weak (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have hdisj2 : pointBall P L ((d : ℤ) - 2) x ∩ C = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun w ⟨hwB, hwC⟩ ↦
      Set.eq_empty_iff_forall_notMem.mp hdisj w ⟨pointBall_mono (by omega) x hwB, hwC⟩
  have hcard2 : 2 ≤ (pointSphere P L (d : ℤ) x ∩ C).ncard := by
    have hsub : ({z₁, z₂} : Set P) ⊆ pointSphere P L (d : ℤ) x ∩ C := fun w hw ↦ by
      rcases hw with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
    simpa [Set.ncard_pair hz_ne] using Set.ncard_le_ncard hsub (Set.toFinite _)
  have hblock := isFamilyBlockingSet_pointSphere_sub_one (P := P) (L := L) (m := m) (s := s)
    (t := t) hst hC hC_card (x := x) (d := d) hd1 hd2 hcard2 hdisj
  exact subset_pointSphere_of_blocking_sub_one (P := P) (L := L) (m := m) (s := s) (t := t)
    hst hC_card (x := x) (d := d) hd1 hd2 hdisj2
    (fun u hu ↦ isFamilyBlockingSet_iff.mp hblock _ ⟨u, hu, rfl⟩)

/-- Theorem `\label{distanceTraces}` (`main.tex`, lines 583–603): under `s ≤ t`, any
`𝒳`-blocking set `C` in a weak generalised `(2 * m)`-gon of order `(s, t)` has size at least
`s + 1`; if `C.ncard = s + 1`, then `C` is a distance `d`-trace for some `1 ≤ d ≤ m`, and
if `s < t` then `d` is odd. -/
theorem distanceTraces_of_isXBlockingSet [IsWeakGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] (hst : s ≤ t) {C : Set P} (hC : IsXBlockingSet P L m C) :
    s + 1 ≤ C.ncard ∧
      (C.ncard = s + 1 → ∃ d : ℕ, IsDistTrace P L m d C ∧ (s < t → Odd d)) := by
  classical
  refine ⟨add_one_le_ncard_of_isXBlockingSet (P := P) (L := L) (m := m) (s := s) (t := t) hC,
    fun hC_card ↦ ?_⟩
  have hm2 : 2 ≤ m := IsWeakGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  have hs1 := IsWeakGeneralizedPolygon.one_le_left (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have : Finite P := finite_points_of_weak (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have : Finite L := finite_lines_of_weak (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have hconn := IsWeakGeneralizedPolygon.connected_leviGraph (P := P) (L := L) (n := 2 * m)
  have hdiam := IsWeakGeneralizedPolygon.ediam_leviGraph (P := P) (L := L) (n := 2 * m)
  let F : Finset (P × P) := (Set.toFinite {q : P × P | q.1 ∈ C ∧ q.2 ∈ C ∧ q.1 ≠ q.2}).toFinset
  have hF_ne : F.Nonempty := by
    obtain ⟨u, v, hu, hv, huv⟩ := (Set.one_lt_ncard_iff (Set.toFinite C)).mp (by omega)
    exact ⟨(u, v), (Set.Finite.mem_toFinset _).mpr ⟨hu, hv, huv⟩⟩
  obtain ⟨⟨z₁, z₂⟩, hz_mem, hz_min⟩ := Finset.exists_min_image F
    (fun q : P × P ↦ (leviGraph P L).dist (Sum.inl q.1) (Sum.inl q.2)) hF_ne
  rw [Set.Finite.mem_toFinset] at hz_mem; rcases hz_mem with ⟨hz₁C, hz₂C, hz_ne⟩
  dsimp only at hz₁C hz₂C hz_ne hz_min
  have hed_le_diam : (leviGraph P L).edist (Sum.inl z₁) (Sum.inl z₂) ≤ (2 * m : ℕ) :=
    SimpleGraph.edist_le_ediam.trans hdiam.le
  obtain ⟨d, hd_eq⟩ :=
    even_dist_leviGraph_inl_inl (lt_of_le_of_lt hed_le_diam (ENat.natCast_lt_top _))
  rw [← two_mul] at hd_eq
  have hd_pos : 0 < 2 * d := by
    rw [← hd_eq]; by_contra h0
    exact hz_ne (Sum.inl.inj ((hconn _ _).dist_eq_zero_iff.mp (by omega)))
  have hd_le_diam : 2 * d ≤ 2 * m := by
    rw [← (hconn _ _).coe_dist_eq_edist, hd_eq, Nat.cast_le] at hed_le_diam; exact hed_le_diam
  have hd1 : 1 ≤ d := by omega
  have hdm : d ≤ m := by omega
  have hmin_all : ∀ ⦃u v : P⦄, u ∈ C → v ∈ C → u ≠ v →
      2 * d ≤ (leviGraph P L).dist (Sum.inl u) (Sum.inl v) := fun u v hu hv huv ↦ by
    rw [← hd_eq]; exact hz_min (u, v) ((Set.Finite.mem_toFinset _).mpr ⟨hu, hv, huv⟩)
  obtain ⟨x, y, hopp, hz₁_tr, hz₂_tr⟩ :=
    exists_opposite_mem_distTrace_of_dist_eq (P := P) (L := L) (m := m) hd1 hdm hd_eq
  have hx_disj : pointBall P L ((d : ℤ) - 1) x ∩ C = ∅ := by
    ext w; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hwB hwC; rw [mem_pointBall_iff, show ((d : ℤ) - 1).toNat = d - 1 by omega] at hwB
    have hz₁_sp := (mem_distTrace_iff.mp hz₁_tr).1
    rw [mem_pointSphere_iff, Int.toNat_natCast] at hz₁_sp
    have hw_ne : w ≠ z₁ := fun h ↦ by
      subst h; rw [hz₁_sp.2] at hwB; have := Nat.cast_le.mp hwB.2; omega
    have hed_le : (leviGraph P L).edist (Sum.inl w) (Sum.inl z₁) ≤ ((2 * d - 1 : ℕ) : ℕ∞) :=
      (leviGraph P L).edist_triangle.trans
        ((add_le_add ((leviGraph P L).edist_comm.trans_le hwB.2) hz₁_sp.2.le).trans
          (by norm_cast; omega))
    rw [← (hconn _ _).coe_dist_eq_edist, Nat.cast_le] at hed_le
    have := hmin_all hwC hz₁C hw_ne; omega
  obtain ⟨hC_sub_x, hst_x⟩ := subset_pointSphere_of_disj_pair (P := P) (L := L) (m := m)
    (s := s) (t := t) hst hC hC_card hd1 (by omega) hz_ne hz₁C hz₂C
    (mem_distTrace_iff.mp hz₁_tr).1 (mem_distTrace_iff.mp hz₂_tr).1 hx_disj
  have hC_sub_y : C ⊆ pointSphere P L (2 * (m : ℤ) - (d : ℤ)) y := by
    by_cases hd_eq1 : d = 1
    · subst hd_eq1
      have hy_sp := (mem_distTrace_iff.mp hz₁_tr).2
      have hto : (2 * (m : ℤ) - (1 : ℕ)).toNat = 2 * m - 1 := by omega
      rw [mem_pointSphere_iff, hto] at hy_sp
      obtain ⟨l', rfl⟩ := inr_of_odd_mem_pointSphere (P := P) (L := L) (x := y)
        (d := 2 * m - 1) (p := z₁) ⟨m - 1, by omega⟩
        (by rw [mem_pointSphere_iff, Int.toNat_natCast]; exact ⟨by omega, hy_sp.2⟩)
      intro p hpC
      have hp_x := hC_sub_x hpC; rw [mem_pointSphere_iff, Int.toNat_natCast] at hp_x
      have hed_xp : (leviGraph P L).edist x (Sum.inl p) = 1 := by simpa using hp_x.2
      have hed_xy : (leviGraph P L).edist x (Sum.inr l') = (2 * m : ℕ) := isOpposite_iff.mp hopp
      have hed_le : (leviGraph P L).edist (Sum.inr l') (Sum.inl p) ≤ (2 * m : ℕ) :=
        SimpleGraph.edist_le_ediam.trans hdiam.le
      have hed_ge : ((2 * m - 1 : ℕ) : ℕ∞) ≤ (leviGraph P L).edist (Sum.inr l') (Sum.inl p) := by
        have htri := (leviGraph P L).edist_triangle (u := x) (v := Sum.inl p) (w := Sum.inr l')
        rw [hed_xy, hed_xp] at htri
        obtain ⟨r, hr⟩ :=
          ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hed_le (ENat.natCast_lt_top _)).ne
        rw [(leviGraph P L).edist_comm (u := Sum.inl p), ← hr] at htri
        have hle : 2 * m ≤ 1 + r := by norm_cast at htri
        rw [← hr]; exact Nat.cast_le.mpr (by omega)
      have hodd := odd_dist_leviGraph_inr_inl (P := P) (L := L) (l := l') (p := p)
        (lt_of_le_of_lt hed_le (ENat.natCast_lt_top _))
      have hdist_eq : (leviGraph P L).dist (Sum.inr l') (Sum.inl p) = 2 * m - 1 := by
        rw [← (hconn _ _).coe_dist_eq_edist, Nat.cast_le] at hed_ge hed_le
        obtain ⟨k, hk⟩ := hodd; omega
      rw [mem_pointSphere_iff, hto]
      exact ⟨by omega, by rw [← (hconn _ _).coe_dist_eq_edist, hdist_eq]⟩
    · have hd2 : 2 ≤ d := by omega
      let d' := 2 * m - d; have hd'_eq : (d' : ℤ) = 2 * (m : ℤ) - (d : ℤ) := by omega
      have hy_disj : pointBall P L ((d' : ℤ) - 1) y ∩ C = ∅ := by
        ext w; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hwB hwC; rw [mem_pointBall_iff, show ((d' : ℤ) - 1).toNat = d' - 1 by omega] at hwB
        have hw_x := hC_sub_x hwC; rw [mem_pointSphere_iff, Int.toNat_natCast] at hw_x
        have hed_xy : (leviGraph P L).edist x y ≤ ((2 * m - 1 : ℕ) : ℕ∞) :=
          (leviGraph P L).edist_triangle.trans
            ((add_le_add hw_x.2.le ((leviGraph P L).edist_comm.trans_le hwB.2)).trans
              (by norm_cast; omega))
        rw [isOpposite_iff.mp hopp, Nat.cast_le] at hed_xy; omega
      have hsub := (subset_pointSphere_of_disj_pair (P := P) (L := L) (m := m) (s := s) (t := t)
        hst hC hC_card (x := y) (d := d') (by omega) (by omega) hz_ne hz₁C hz₂C
        (hd'_eq ▸ (mem_distTrace_iff.mp hz₁_tr).2)
        (hd'_eq ▸ (mem_distTrace_iff.mp hz₂_tr).2) hy_disj).1
      simpa [hd'_eq] using hsub
  have htr_card_le : (distTrace P L m d x y).ncard ≤ C.ncard := by
    have h1 := ncard_distTrace_le_gammaSphere_one (P := P) (L := L) (m := m) (d := d) hopp hd1 hdm
    have h2 : (gammaSphere P L 1 x).ncard = s + 1 := by
      rw [gammaSphere_one]; rcases x with p₀ | l₀
      · rw [HasPolygonOrder.ncard_adj_leviGraph_inl (s := s) (t := t) p₀, hst_x p₀ rfl]
      · exact HasPolygonOrder.ncard_adj_leviGraph_inr (s := s) (t := t) l₀
    omega
  have hC_eq_tr := Set.eq_of_subset_of_ncard_le
    (fun p hpC ↦ mem_distTrace_iff.mpr ⟨hC_sub_x hpC, hC_sub_y hpC⟩) htr_card_le (Set.toFinite _)
  have hodd_d : s < t → Odd d := fun hlt ↦ by
    by_contra hnot
    obtain ⟨p₀, rfl⟩ := inl_of_even_mem_pointSphere (Nat.not_odd_iff_even.mp hnot) (hC_sub_x hz₁C)
    have := hst_x p₀ rfl; omega
  exact ⟨d, isDistTrace_iff.mpr ⟨hd1, hdm, ⟨z₁, hz₁C⟩, x, y, hopp, hC_eq_tr⟩, hodd_d⟩

end Characterisation

/-! ### Section 3: Perp-Geometry and Projective Points -/

section PerpGeometry

variable {P L : Type*} [Membership P L]

private lemma exists_mem_perpLine {m : ℕ} {x : P}
    (hPP : ProjectivePlane (PerpPoint P L x) (PerpLine P L m x)) (ℓ : PerpLine P L m x) :
    ∃ w : PerpPoint P L x, w ∈ ℓ := by
  classical
  obtain ⟨_, _, _, la, lb, _, -, -, h2a, h2b, -⟩ :=
    @ProjectivePlane.exists_config (PerpPoint P L x) (PerpLine P L m x) _ hPP
  have hlab : la ≠ lb := fun heq ↦ h2a (heq ▸ h2b)
  let l' := if la = ℓ then lb else la
  have hl' : l' ≠ ℓ := by
    dsimp [l']; split_ifs with h
    · exact fun heq ↦ hlab (h.trans heq.symm)
    · exact h
  exact ⟨@HasPoints.mkPoint _ _ _ hPP.toHasPoints l' ℓ hl',
    (@HasPoints.mkPoint_ax _ _ _ hPP.toHasPoints l' ℓ hl').2⟩

/-- Section 2.4 lemma (`main.tex`, lines 637–645): if `x` is a projective point of a weak
generalised `(2 * m)`-gon `(P, L)` and `y` is opposite `x`, then the distance `2`-trace
`T_{2, x, y}` is an `𝒳`-blocking set. -/
theorem isXBlockingSet_distTrace_two_of_isProjectivePoint {m : ℕ}
    [hW : IsWeakGeneralizedPolygon P L (2 * m)] {x y : P}
    (hx : IsProjectivePoint P L m x) (hxy : IsOpposite P L (2 * m) (Sum.inl x) (Sum.inl y)) :
    IsXBlockingSet P L m (distTrace P L m 2 (Sum.inl x) (Sum.inl y)) := by
  have hm2 : 2 ≤ m := IsWeakGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  have hconn := IsWeakGeneralizedPolygon.connected_leviGraph (P := P) (L := L) (n := 2 * m)
  have hdiam := IsWeakGeneralizedPolygon.ediam_leviGraph (P := P) (L := L) (n := 2 * m)
  obtain ⟨hPP⟩ := (isProjectivePoint_def m x).mp hx
  let T := distTrace P L m 2 (Sum.inl x) (Sum.inl y)
  let lT : PerpLine P L m x := PerpLine.ofTrace T ⟨y, hxy, rfl⟩
  rw [isXBlockingSet_iff]; intro v
  have hed_le : (leviGraph P L).edist (Sum.inl x) (Sum.inl v) ≤ (2 * m : ℕ) :=
    SimpleGraph.edist_le_ediam.trans hdiam.le
  obtain ⟨k, hk⟩ := even_dist_leviGraph_inl_inl (lt_of_le_of_lt hed_le (ENat.natCast_lt_top _))
  rw [← two_mul] at hk
  have hk_le : k ≤ m := by rw [← (hconn _ _).coe_dist_eq_edist, hk, Nat.cast_le] at hed_le; omega
  rcases eq_or_lt_of_le hk_le with hkm | hk_lt
  · have hxv : IsOpposite P L (2 * m) (Sum.inl x) (Sum.inl v) := by
      rw [isOpposite_iff, ← (hconn _ _).coe_dist_eq_edist, hk, hkm]
    let Tv := distTrace P L m 2 (Sum.inl x) (Sum.inl v)
    let lv : PerpLine P L m x := PerpLine.ofTrace Tv ⟨v, hxv, rfl⟩
    by_cases hlv : lv = lT
    · have hTv_eq : Tv = T := by injection hlv
      obtain ⟨w, hwT⟩ := exists_mem_perpLine hPP lT; rw [mem_perpLine_ofTrace_iff] at hwT
      exact ⟨w.1, hwT,
        pointSphere_subset_pointBall _ _ (mem_distTrace_iff.mp (hTv_eq.symm ▸ hwT)).2⟩
    · let w := @HasPoints.mkPoint _ _ _ hPP.toHasPoints lv lT hlv
      have hw_ax := @HasPoints.mkPoint_ax _ _ _ hPP.toHasPoints lv lT hlv
      exact ⟨w.1, (mem_perpLine_ofTrace_iff _).mp hw_ax.2, pointSphere_subset_pointBall _ _
        (mem_distTrace_iff.mp ((mem_perpLine_ofTrace_iff _).mp hw_ax.1)).2⟩
  · by_cases hvx : v = x
    · subst hvx; obtain ⟨w, hwT⟩ := exists_mem_perpLine hPP lT; rw [mem_perpLine_ofTrace_iff] at hwT
      exact ⟨w.1, hwT, pointBall_mono (by omega : (2 : ℤ) ≤ 2 * (m : ℤ) - 2) (Sum.inl v) w.2⟩
    · have hk_pos : 1 ≤ k := by
        by_contra h0; rw [show k = 0 by omega, MulZeroClass.mul_zero] at hk
        exact hvx (Sum.inl.inj ((hconn _ _).dist_eq_zero_iff.mp hk)).symm
      obtain ⟨w, hw_len⟩ := hconn.exists_walk_length_eq_dist (Sum.inl x) (Sum.inl v)
      rw [hk] at hw_len
      obtain ⟨l, hl_get, hxl⟩ : ∃ l : L, w.getVert 1 = Sum.inr l ∧ x ∈ l := by
        have hadj := w.adj_getVert_succ (by omega : 0 < w.length)
        rw [SimpleGraph.Walk.getVert_zero] at hadj
        rcases hv1 : w.getVert 1 with p₁ | l₁
        · exact False.elim (not_leviGraph_adj_inl_inl (hv1 ▸ hadj))
        · exact ⟨l₁, rfl, leviGraph_adj_inl_inr.mp (hv1 ▸ hadj)⟩
      obtain ⟨r, hr_get, hrl⟩ : ∃ r : P, w.getVert 2 = Sum.inl r ∧ r ∈ l := by
        have hadj := w.adj_getVert_succ (by omega : 1 < w.length); rw [hl_get] at hadj
        rcases hv2 : w.getVert 2 with r | l₂
        · rw [hv2] at hadj; exact ⟨r, rfl, leviGraph_adj_inr_inl.mp hadj⟩
        · exact False.elim (not_leviGraph_adj_inr_inr (hv2 ▸ hadj))
      have hed_rv : (leviGraph P L).edist (Sum.inl r) (Sum.inl v) ≤ ((2 * m - 4 : ℕ) : ℕ∞) := by
        let w' : (leviGraph P L).Walk (Sum.inl r) (Sum.inl v) := (w.drop 2).copy hr_get rfl
        have hw'_len : w'.length ≤ 2 * m - 4 := by
          simp only [w', SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length, hw_len]; omega
        exact w'.edist_le.trans (Nat.cast_le.mpr hw'_len)
      let lL : PerpLine P L m x := PerpLine.ofIncidentLine l hxl
      have hne_L : lL ≠ lT := fun h ↦ by dsimp [lL, lT] at h; cases h
      let s₀ := @HasPoints.mkPoint _ _ _ hPP.toHasPoints lL lT hne_L
      have hs₀_ax := @HasPoints.mkPoint_ax _ _ _ hPP.toHasPoints lL lT hne_L
      have hs₀_l : (s₀ : P) ∈ l := (mem_perpLine_ofIncidentLine_iff hxl).mp hs₀_ax.1
      have hed_rs : (leviGraph P L).edist (Sum.inl r) (Sum.inl s₀.1) ≤ (2 : ℕ) :=
        (SimpleGraph.Walk.cons (leviGraph_adj_inl_inr.mpr hrl)
          (SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr hs₀_l) .nil)).edist_le
      have hed_vs :
          (leviGraph P L).edist (Sum.inl v) (Sum.inl s₀.1) ≤ ((2 * m - 2 : ℕ) : ℕ∞) :=
        (leviGraph P L).edist_triangle.trans
          ((add_le_add ((leviGraph P L).edist_comm.trans_le hed_rv) hed_rs).trans
            (by norm_cast; omega))
      refine ⟨s₀.1, (mem_perpLine_ofTrace_iff _).mp hs₀_ax.2, ?_⟩
      rw [mem_pointBall_iff]
      exact ⟨by omega, by rwa [show (2 * (m : ℤ) - 2).toNat = 2 * m - 2 by omega]⟩

end PerpGeometry

/-- Disproof of the literal punctured perp-geometry on `𝒫₂(x)` (`main.tex`, line 629): in every
weak generalised `(2 * m)`-gon `(P, L)` and for every point `x : P`, `(𝒫₂(x), ℒ₁(x) ∪ …)` is
never a projective plane because any two lines of `ℒ₁(x)` are disjoint inside `𝒫₂(x)`. -/
theorem not_isPuncturedProjectivePoint (P L : Type*) [Membership P L] (m : ℕ)
    [hW : IsWeakGeneralizedPolygon P L (2 * m)] (x : P) :
    ¬ IsPuncturedProjectivePoint P L m x := by
  intro hx; rw [isPuncturedProjectivePoint_def] at hx; obtain ⟨hPP⟩ := hx
  obtain ⟨l₁, l₂, hl₁, hl₂, hne⟩ := hW.two_le_linesThrough x
  let ℓ₁ : PuncturedPerpLine P L m x := ⟨PerpLine.ofIncidentLine l₁ hl₁⟩
  let ℓ₂ : PuncturedPerpLine P L m x := ⟨PerpLine.ofIncidentLine l₂ hl₂⟩
  have hℓ : ℓ₁ ≠ ℓ₂ := fun heq ↦ by
    have heq' := congrArg PuncturedPerpLine.line heq; injection heq' with hl_eq; exact hne hl_eq
  let p := @HasPoints.mkPoint _ _ _ hPP.toHasPoints ℓ₁ ℓ₂ hℓ
  have hp_ax := @HasPoints.mkPoint_ax _ _ _ hPP.toHasPoints ℓ₁ ℓ₂ hℓ
  have hp_ne : (p : P) ≠ x := fun hpx ↦ by
    have hp_sp := p.2; rw [mem_pointSphere_iff, hpx, SimpleGraph.edist_self] at hp_sp; simp at hp_sp
  exact hne ((IsWeakGeneralizedPolygon.partialLinear (P := P) (L := L) (n := 2 * m)).eq_of_ne_point
    hp_ne ((mem_puncturedPerpLine_ofIncidentLine_iff hl₁).mp hp_ax.1) hl₁
    ((mem_puncturedPerpLine_ofIncidentLine_iff hl₂).mp hp_ax.2) hl₂)

/-! ### Section 4: `W(2)` Counterexample and Fano Perp-Geometry Witness -/

section SymplecticTwoWitnesses

private def sympTwoForm (p q : Fin 15) : Bool :=
  let u := symplecticTwoVec p; let v := symplecticTwoVec q
  u 0 * v 1 + u 1 * v 0 + u 2 * v 3 + u 3 * v 2 == 0

private lemma sympTwoForm_iff_exists_line (p q : Fin 15) :
    sympTwoForm p q = true ↔ ∃ l : SymplecticTwoLine, p ∈ l ∧ q ∈ l := by
  have h : sympTwoForm p q = true ↔
      ∃ i : Fin 15, symplecticTwoInc p i = true ∧ symplecticTwoInc q i = true := by
    fin_cases p <;> revert q <;> decide
  exact h.trans ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i⟩, hi⟩, fun ⟨⟨i⟩, hi⟩ ↦ ⟨i, hi⟩⟩

private lemma isWeakGeneralizedPolygon_symplecticTwo :
    IsWeakGeneralizedPolygon SymplecticTwoPoint SymplecticTwoLine (2 * 2) :=
  (IsThickGeneralizedPolygon.of_isGeneralizedPolygon (n := 4)
    (hG := IsGeneralizedQuadrangle.isGeneralizedPolygon_four)).toIsWeakGeneralizedPolygon

private lemma hasPolygonOrder_symplecticTwo :
    HasPolygonOrder SymplecticTwoPoint SymplecticTwoLine 2 2 := by
  apply HasPolygonOrder.of_pointCount_eq_of_lineCount_eq
  · intro ⟨i⟩; change Nat.card { p : Fin 15 // symplecticTwoInc p i = true } = 3
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact (by decide : ∀ j : Fin 15,
      (Finset.univ.filter fun p : Fin 15 ↦ symplecticTwoInc p j = true).card = 3) i
  · intro p
    let e : { l : SymplecticTwoLine // p ∈ l } ≃ { i : Fin 15 // symplecticTwoInc p i = true } :=
      ⟨fun l ↦ ⟨l.1.idx, l.2⟩, fun i ↦ ⟨⟨i.1⟩, i.2⟩, fun ⟨⟨_⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    change Nat.card { l : SymplecticTwoLine // p ∈ l } = 3
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact (by decide : ∀ q : Fin 15,
      (Finset.univ.filter fun i : Fin 15 ↦ symplecticTwoInc q i = true).card = 3) p

private lemma mem_pointBall_one_inl_iff {P L : Type*} [Membership P L]
    [IsWeakGeneralizedPolygon P L (2 * 2)] {p q : P} :
    q ∈ pointBall P L 1 (Sum.inl p) ↔ q = p := by
  rw [mem_pointBall_iff]; constructor
  · rintro ⟨_, hed⟩
    have hconn := IsWeakGeneralizedPolygon.connected_leviGraph (P := P) (L := L) (n := 4)
    obtain ⟨k, hk⟩ := even_dist_leviGraph_inl_inl (lt_of_le_of_lt hed (ENat.natCast_lt_top _))
    rw [← (hconn _ _).coe_dist_eq_edist, Int.toNat_one, Nat.cast_le] at hed
    exact (Sum.inl.inj ((hconn _ _).dist_eq_zero_iff.mp (by omega))).symm
  · rintro rfl; exact ⟨by omega, by simp⟩

private lemma mem_pointBall_two_inl_iff {P L : Type*} [Membership P L]
    [hW : IsWeakGeneralizedPolygon P L (2 * 2)] {p q : P} :
    q ∈ pointBall P L 2 (Sum.inl p) ↔ ∃ l : L, p ∈ l ∧ q ∈ l := by
  rw [mem_pointBall_iff]; constructor
  · rintro ⟨_, hed⟩; by_cases hpq : q = p
    · subst hpq; obtain ⟨l, _, hl, -⟩ := hW.two_le_linesThrough q; exact ⟨l, hl, hl⟩
    · have hconn := IsWeakGeneralizedPolygon.connected_leviGraph (P := P) (L := L) (n := 4)
      obtain ⟨k, hk⟩ := even_dist_leviGraph_inl_inl (lt_of_le_of_lt hed (ENat.natCast_lt_top _))
      rw [← (hconn _ _).coe_dist_eq_edist, show (2 : ℤ).toNat = 2 by decide, Nat.cast_le] at hed
      have hne0 : (leviGraph P L).dist (Sum.inl p) (Sum.inl q) ≠ 0 :=
        fun h0 ↦ hpq (Sum.inl.inj ((hconn _ _).dist_eq_zero_iff.mp h0)).symm
      have hed2 : (leviGraph P L).edist (Sum.inl p) (Sum.inl q) = 2 := by
        rw [← (hconn _ _).coe_dist_eq_edist, show (leviGraph P L).dist (Sum.inl p) (Sum.inl q) = 2
          by omega, Nat.cast_two]
      obtain ⟨u, hu₁, hu₂⟩ := (SimpleGraph.edist_eq_two_iff.mp hed2).2.2
      rw [SimpleGraph.mem_neighborSet] at hu₁ hu₂; rcases u with r | l
      · exact False.elim (not_leviGraph_adj_inl_inl hu₁)
      · exact ⟨l, leviGraph_adj_inl_inr.mp hu₁, leviGraph_adj_inl_inr.mp hu₂⟩
  · rintro ⟨l, hpl, hql⟩
    exact ⟨by omega, (SimpleGraph.Walk.cons (leviGraph_adj_inl_inr.mpr hpl)
      (SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr hql) .nil)).edist_le.trans (by simp)⟩

private lemma mem_pointSphere_two_inl_iff {P L : Type*} [Membership P L]
    [IsWeakGeneralizedPolygon P L (2 * 2)] {p q : P} :
    q ∈ pointSphere P L 2 (Sum.inl p) ↔ q ≠ p ∧ ∃ l : L, p ∈ l ∧ q ∈ l := by
  constructor
  · intro hq; have hball := mem_pointBall_two_inl_iff.mp (pointSphere_subset_pointBall _ _ hq)
    rw [mem_pointSphere_iff] at hq; exact ⟨by rintro rfl; simp at hq, hball⟩
  · rintro ⟨hne, hex⟩; have hball := mem_pointBall_two_inl_iff.mpr hex
    rw [mem_pointBall_iff] at hball
    have hconn := IsWeakGeneralizedPolygon.connected_leviGraph (P := P) (L := L) (n := 4)
    obtain ⟨k, hk⟩ := even_dist_leviGraph_inl_inl (lt_of_le_of_lt hball.2 (ENat.natCast_lt_top _))
    have hb2 := hball.2
    rw [← (hconn _ _).coe_dist_eq_edist, show (2 : ℤ).toNat = 2 by decide, Nat.cast_le] at hb2
    have hne0 : (leviGraph P L).dist (Sum.inl p) (Sum.inl q) ≠ 0 :=
      fun h0 ↦ hne (Sum.inl.inj ((hconn _ _).dist_eq_zero_iff.mp h0)).symm
    rw [mem_pointSphere_iff]
    exact ⟨by omega, by rw [show (2 : ℤ).toNat = 2 by decide, ← (hconn _ _).coe_dist_eq_edist,
      show (leviGraph P L).dist (Sum.inl p) (Sum.inl q) = 2 by omega]⟩

private lemma isOpposite_four_inl_inl_iff {P L : Type*} [Membership P L]
    [IsWeakGeneralizedPolygon P L (2 * 2)] {p q : P} :
    IsOpposite P L (2 * 2) (Sum.inl p) (Sum.inl q) ↔ ¬ ∃ l : L, p ∈ l ∧ q ∈ l := by
  rw [isOpposite_iff, ← mem_pointBall_two_inl_iff, mem_pointBall_iff]
  have hconn := IsWeakGeneralizedPolygon.connected_leviGraph (P := P) (L := L) (n := 4)
  have hdiam := IsWeakGeneralizedPolygon.ediam_leviGraph (P := P) (L := L) (n := 4)
  have hed_le : (leviGraph P L).edist (Sum.inl p) (Sum.inl q) ≤ (4 : ℕ) :=
    SimpleGraph.edist_le_ediam.trans hdiam.le
  obtain ⟨k, hk⟩ := even_dist_leviGraph_inl_inl (lt_of_le_of_lt hed_le (ENat.natCast_lt_top _))
  rw [← (hconn _ _).coe_dist_eq_edist] at hed_le ⊢
  have hle4 : (leviGraph P L).dist (Sum.inl p) (Sum.inl q) ≤ 4 := by norm_cast at hed_le
  rw [show (2 : ℤ).toNat = 2 by decide, show 2 * 2 = 4 by decide]; constructor
  · intro heq ⟨_, hle⟩; norm_cast at heq hle; omega
  · intro hnot
    have hgt : ¬ (leviGraph P L).dist (Sum.inl p) (Sum.inl q) ≤ 2 :=
      fun hle ↦ hnot ⟨by omega, by exact_mod_cast hle⟩
    rw [show (leviGraph P L).dist (Sum.inl p) (Sum.inl q) = 4 by omega]

private lemma sympTwo_mem_pointBall_two_iff (p q : Fin 15) :
    q ∈ pointBall SymplecticTwoPoint SymplecticTwoLine 2 (Sum.inl p) ↔ sympTwoForm p q = true :=
  have := isWeakGeneralizedPolygon_symplecticTwo
  mem_pointBall_two_inl_iff.trans (sympTwoForm_iff_exists_line p q).symm

private lemma sympTwo_mem_pointSphere_two_iff (p q : Fin 15) :
    q ∈ pointSphere SymplecticTwoPoint SymplecticTwoLine 2 (Sum.inl p) ↔
      q ≠ p ∧ sympTwoForm p q = true :=
  have := isWeakGeneralizedPolygon_symplecticTwo
  mem_pointSphere_two_inl_iff.trans (and_congr Iff.rfl (sympTwoForm_iff_exists_line p q).symm)

private lemma sympTwo_isOpposite_iff (p q : Fin 15) :
    IsOpposite SymplecticTwoPoint SymplecticTwoLine (2 * 2) (Sum.inl p) (Sum.inl q) ↔
      sympTwoForm p q = false := by
  have := isWeakGeneralizedPolygon_symplecticTwo
  rw [isOpposite_four_inl_inl_iff, ← sympTwoForm_iff_exists_line]; cases sympTwoForm p q <;> simp

private lemma sympTwo_mem_distTrace_two_iff (p y q : Fin 15) :
    q ∈ distTrace SymplecticTwoPoint SymplecticTwoLine 2 2 (Sum.inl p) (Sum.inl y) ↔
      q ≠ p ∧ sympTwoForm p q = true ∧ q ≠ y ∧ sympTwoForm y q = true := by
  rw [mem_distTrace_iff, show (2 * ((2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) = 2 by omega,
    show ((2 : ℕ) : ℤ) = 2 by rfl,
    sympTwo_mem_pointSphere_two_iff, sympTwo_mem_pointSphere_two_iff]
  tauto

/-- Counterexample showing Lemma `\label{traceLines}` fails when `C.ncard = s + 1` is omitted:
on `W(2)` (`s = t = 2`), fixing a point `p` and incident line `l₀`, the `12`-point complement
`C = {q | q ∉ l₀}` is an `𝒳`-blocking set satisfying `2 ≤ (𝒫₂(p) ∩ C).ncard` and
`𝒫_{≤ 1}(p) ∩ C = ∅`, yet `l₀ ∈ Γ₁(p)` has `C ∩ 𝒫₁(l₀) = ∅`. -/
theorem not_traceLines_without_card_symplecticTwo :
    ∃ (C : Set SymplecticTwoPoint) (p : SymplecticTwoPoint) (l₀ : SymplecticTwoLine),
      IsWeakGeneralizedPolygon SymplecticTwoPoint SymplecticTwoLine (2 * 2) ∧
      HasPolygonOrder SymplecticTwoPoint SymplecticTwoLine 2 2 ∧
      IsXBlockingSet SymplecticTwoPoint SymplecticTwoLine 2 C ∧
      C.ncard = 12 ∧
      2 ≤ (pointSphere SymplecticTwoPoint SymplecticTwoLine 2 (Sum.inl p) ∩ C).ncard ∧
      pointBall SymplecticTwoPoint SymplecticTwoLine ((2 : ℤ) - 1) (Sum.inl p) ∩ C = ∅ ∧
      Sum.inr l₀ ∈ gammaSphere SymplecticTwoPoint SymplecticTwoLine 1 (Sum.inl p) ∧
      C ∩ pointSphere SymplecticTwoPoint SymplecticTwoLine ((2 : ℤ) - 1) (Sum.inr l₀) = ∅ ∧
      ¬ IsFamilyBlockingSet
          {S : Set SymplecticTwoPoint |
            ∃ y ∈ gammaSphere SymplecticTwoPoint SymplecticTwoLine 1 (Sum.inl p),
              S = pointSphere SymplecticTwoPoint SymplecticTwoLine ((2 : ℤ) - 1) y} C := by
  have hW := isWeakGeneralizedPolygon_symplecticTwo; have hO := hasPolygonOrder_symplecticTwo
  let p₀ : SymplecticTwoPoint := 0; let l₀ : SymplecticTwoLine := ⟨0⟩
  let C : Set SymplecticTwoPoint := {q : SymplecticTwoPoint | q ∉ l₀}
  have hp₀l₀ : p₀ ∈ l₀ := show symplecticTwoInc 0 0 = true by decide
  have hX : IsXBlockingSet SymplecticTwoPoint SymplecticTwoLine 2 C := by
    rw [isXBlockingSet_iff]; intro v
    obtain ⟨q, hqC, hqB⟩ := (by decide : ∀ u : Fin 15,
      ∃ q : Fin 15, symplecticTwoInc q 0 = false ∧ sympTwoForm u q = true) v
    refine ⟨q, show ¬ (symplecticTwoInc q 0 = true) by simp [hqC], ?_⟩
    rw [show (2 * ((2 : ℕ) : ℤ) - 2 : ℤ) = 2 by omega, sympTwo_mem_pointBall_two_iff]; exact hqB
  have hC_card : C.ncard = 12 := by
    have heq : C = ↑(Finset.univ.filter fun q : Fin 15 ↦ !symplecticTwoInc q 0) := by
      ext q; change ¬ (symplecticTwoInc q 0 = true) ↔ _; simp
    rw [heq, Set.ncard_coe_finset]; decide
  have h2 : 2 ≤ (pointSphere SymplecticTwoPoint SymplecticTwoLine 2 (Sum.inl p₀) ∩ C).ncard := by
    have heq : pointSphere SymplecticTwoPoint SymplecticTwoLine 2 (Sum.inl p₀) ∩ C =
        ↑(Finset.univ.filter fun q : Fin 15 ↦
          decide (q ≠ p₀) && sympTwoForm p₀ q && !symplecticTwoInc q 0) := by
      ext q; simp only [Set.mem_inter_iff, sympTwo_mem_pointSphere_two_iff, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true']
      change (q ≠ p₀ ∧ sympTwoForm p₀ q = true) ∧ ¬ (symplecticTwoInc q 0 = true) ↔ _; simp
    rw [heq, Set.ncard_coe_finset]; decide
  have hdisj :
      pointBall SymplecticTwoPoint SymplecticTwoLine ((2 : ℤ) - 1) (Sum.inl p₀) ∩ C = ∅ := by
    ext q; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rw [show ((2 : ℤ) - 1 : ℤ) = 1 by omega, mem_pointBall_one_inl_iff]
    rintro rfl hqC; exact hqC hp₀l₀
  have hl₀_mem :
      Sum.inr l₀ ∈ gammaSphere SymplecticTwoPoint SymplecticTwoLine 1 (Sum.inl p₀) := by
    rw [gammaSphere_one, Set.mem_ofPred_eq]; exact leviGraph_adj_inl_inr.mpr hp₀l₀
  have hl₀_disj :
      C ∩ pointSphere SymplecticTwoPoint SymplecticTwoLine ((2 : ℤ) - 1) (Sum.inr l₀) = ∅ := by
    rw [show ((2 : ℤ) - 1 : ℤ) = 1 by omega, pointSphere_one_inr]; ext q; simp [C]
  have hnot : ¬ IsFamilyBlockingSet
      {S : Set SymplecticTwoPoint |
        ∃ y ∈ gammaSphere SymplecticTwoPoint SymplecticTwoLine 1 (Sum.inl p₀),
          S = pointSphere SymplecticTwoPoint SymplecticTwoLine ((2 : ℤ) - 1) y} C := fun hfam ↦ by
    have hne := isFamilyBlockingSet_iff.mp hfam _ ⟨Sum.inr l₀, hl₀_mem, rfl⟩
    rw [hl₀_disj] at hne; exact Set.not_nonempty_empty hne
  exact ⟨C, p₀, l₀, hW, hO, hX, hC_card, h2, hdisj, hl₀_mem, hl₀_disj, hnot⟩

private def fanoPtFin : Fin 7 → Fin 15
  | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 7 | 4 => 8 | 5 => 11 | 6 => 12

private def fanoLineBool : Fin 7 → Fin 15 → Bool
  | 0, q => symplecticTwoInc q 0
  | 1, q => symplecticTwoInc q 3
  | 2, q => symplecticTwoInc q 4
  | 3, q => decide (q ≠ 0) && sympTwoForm 0 q && decide (q ≠ 1) && sympTwoForm 1 q
  | 4, q => decide (q ≠ 0) && sympTwoForm 0 q && decide (q ≠ 5) && sympTwoForm 5 q
  | 5, q => decide (q ≠ 0) && sympTwoForm 0 q && decide (q ≠ 9) && sympTwoForm 9 q
  | 6, q => decide (q ≠ 0) && sympTwoForm 0 q && decide (q ≠ 13) && sympTwoForm 13 q

private def fanoInc (j a : Fin 7) : Bool := fanoLineBool j (fanoPtFin a)

private def fanoPerpLine : Fin 7 → PerpLine SymplecticTwoPoint SymplecticTwoLine 2 0
  | 0 => .ofIncidentLine ⟨0⟩ (show symplecticTwoInc 0 0 = true by decide)
  | 1 => .ofIncidentLine ⟨3⟩ (show symplecticTwoInc 0 3 = true by decide)
  | 2 => .ofIncidentLine ⟨4⟩ (show symplecticTwoInc 0 4 = true by decide)
  | 3 => .ofTrace (distTrace SymplecticTwoPoint SymplecticTwoLine 2 2 (Sum.inl 0) (Sum.inl 1))
      ⟨1, (sympTwo_isOpposite_iff 0 1).mpr (by decide), rfl⟩
  | 4 => .ofTrace (distTrace SymplecticTwoPoint SymplecticTwoLine 2 2 (Sum.inl 0) (Sum.inl 5))
      ⟨5, (sympTwo_isOpposite_iff 0 5).mpr (by decide), rfl⟩
  | 5 => .ofTrace (distTrace SymplecticTwoPoint SymplecticTwoLine 2 2 (Sum.inl 0) (Sum.inl 9))
      ⟨9, (sympTwo_isOpposite_iff 0 9).mpr (by decide), rfl⟩
  | 6 => .ofTrace (distTrace SymplecticTwoPoint SymplecticTwoLine 2 2 (Sum.inl 0) (Sum.inl 13))
      ⟨13, (sympTwo_isOpposite_iff 0 13).mpr (by decide), rfl⟩

private lemma mem_fanoPerpLine_iff (p : PerpPoint SymplecticTwoPoint SymplecticTwoLine 0)
    (j : Fin 7) : p ∈ fanoPerpLine j ↔ fanoLineBool j p.1 = true := by
  fin_cases j <;> simp only [fanoPerpLine, fanoLineBool, mem_perpLine_ofIncidentLine_iff,
    mem_perpLine_ofTrace_iff, sympTwo_mem_distTrace_two_iff, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc] <;> rfl

private lemma mem_perpPoint_iff_exists_fanoPtFin
    (p : PerpPoint SymplecticTwoPoint SymplecticTwoLine 0) : ∃ a : Fin 7, fanoPtFin a = p.1 :=
  (by decide : ∀ q : Fin 15, sympTwoForm 0 q = true → ∃ a : Fin 7, fanoPtFin a = q)
    p.1 ((sympTwo_mem_pointBall_two_iff 0 p.1).mp p.2)

private lemma exists_fanoLineBool_of_perpLine
    (ℓ : PerpLine SymplecticTwoPoint SymplecticTwoLine 2 0) :
    ∃ j : Fin 7, ∀ p : PerpPoint SymplecticTwoPoint SymplecticTwoLine 0,
      p ∈ ℓ ↔ fanoLineBool j p.1 = true := by
  cases ℓ with
  | ofIncidentLine l hl =>
    have hln : ∀ i : Fin 15, symplecticTwoInc 0 i = true →
        ∃ j : Fin 7, ∀ q : Fin 15, symplecticTwoInc q i = fanoLineBool j q := by decide
    obtain ⟨j, hj⟩ := hln l.idx hl
    exact ⟨j, fun p ↦ by
      rw [mem_perpLine_ofIncidentLine_iff hl]
      change symplecticTwoInc p.1 l.idx = true ↔ _; rw [hj p.1]⟩
  | ofTrace T hT =>
    obtain ⟨y, hy_opp, rfl⟩ := hT
    have hdec : ∀ u : Fin 15, sympTwoForm 0 u = false → ∃ j : Fin 7, ∀ q : Fin 15,
        (decide (q ≠ 0) && sympTwoForm 0 q && decide (q ≠ u) && sympTwoForm u q) =
          fanoLineBool j q := fun u ↦ by fin_cases u <;> decide
    obtain ⟨j, hj⟩ := hdec y ((sympTwo_isOpposite_iff 0 y).mp hy_opp)
    refine ⟨j, fun p ↦ ?_⟩; rw [mem_perpLine_ofTrace_iff, sympTwo_mem_distTrace_two_iff, ← hj p.1]
    simp [Bool.and_eq_true, and_assoc]

private lemma perpLine_ext {ℓ₁ ℓ₂ : PerpLine SymplecticTwoPoint SymplecticTwoLine 2 0}
    (h : ∀ p : PerpPoint SymplecticTwoPoint SymplecticTwoLine 0, p ∈ ℓ₁ ↔ p ∈ ℓ₂) : ℓ₁ = ℓ₂ := by
  have h0_pt : (0 : Fin 15) ∈ pointBall SymplecticTwoPoint SymplecticTwoLine 2 (Sum.inl 0) := by
    rw [sympTwo_mem_pointBall_two_iff]; decide
  have h_ne : ∀ (l : SymplecticTwoLine) (hl : (0 : Fin 15) ∈ l) (T : Set SymplecticTwoPoint)
      (hT : ∃ y : SymplecticTwoPoint,
        IsOpposite SymplecticTwoPoint SymplecticTwoLine (2 * 2) (Sum.inl 0) (Sum.inl y) ∧
          T = distTrace SymplecticTwoPoint SymplecticTwoLine 2 2 (Sum.inl 0) (Sum.inl y)),
      ¬ (∀ p : PerpPoint SymplecticTwoPoint SymplecticTwoLine 0,
          p ∈ PerpLine.ofIncidentLine (m := 2) l hl ↔ p ∈ PerpLine.ofTrace T hT) := by
    intro l hl T hT heq; have h0_2 := (heq ⟨0, h0_pt⟩).mp hl
    rw [mem_perpLine_ofTrace_iff] at h0_2; obtain ⟨y, _, rfl⟩ := hT
    exact ((sympTwo_mem_distTrace_two_iff 0 y 0).mp h0_2).1 rfl
  cases ℓ₁ with
  | ofIncidentLine l₁ hl₁ =>
    cases ℓ₂ with
    | ofIncidentLine l₂ hl₂ =>
      have hinj : ∀ i₁ i₂ : Fin 15, symplecticTwoInc 0 i₁ = true → symplecticTwoInc 0 i₂ = true →
          (∀ q : Fin 15, sympTwoForm 0 q = true →
            (symplecticTwoInc q i₁ = true ↔ symplecticTwoInc q i₂ = true)) → i₁ = i₂ := by
        decide
      have hidx := hinj l₁.idx l₂.idx hl₁ hl₂ fun q hq ↦ by
        simpa [mem_perpLine_ofIncidentLine_iff, Membership.mem] using
          h ⟨q, (sympTwo_mem_pointBall_two_iff 0 q).mpr hq⟩
      have hl_eq : l₁ = l₂ := SymplecticTwoLine.ext hidx; subst hl_eq; rfl
    | ofTrace T₂ hT₂ => exact False.elim (h_ne l₁ hl₁ T₂ hT₂ h)
  | ofTrace T₁ hT₁ =>
    cases ℓ₂ with
    | ofIncidentLine l₂ hl₂ => exact False.elim (h_ne l₂ hl₂ T₁ hT₁ fun p ↦ (h p).symm)
    | ofTrace T₂ hT₂ =>
      have hT_eq : T₁ = T₂ := by
        ext q; by_cases hq : q ∈ pointBall SymplecticTwoPoint SymplecticTwoLine 2 (Sum.inl 0)
        · simpa [mem_perpLine_ofTrace_iff] using h ⟨q, hq⟩
        · obtain ⟨y₁, _, rfl⟩ := hT₁; obtain ⟨y₂, _, rfl⟩ := hT₂
          have hnot : ∀ y, q ∉ distTrace SymplecticTwoPoint SymplecticTwoLine 2 2
              (Sum.inl 0) (Sum.inl y) := fun y hm ↦
            hq (pointSphere_subset_pointBall _ _ (mem_distTrace_iff.mp hm).1)
          simp [hnot y₁, hnot y₂]
      subst hT_eq; rfl

/-- Concrete Fano perp-geometry witness on `W(2)`: the point `0` in `W(2)` is projective
(`IsProjectivePoint SymplecticTwoPoint SymplecticTwoLine 2 0`). -/
theorem exists_isProjectivePoint_symplecticTwo :
    IsProjectivePoint SymplecticTwoPoint SymplecticTwoLine 2 0 := by
  classical
  rw [isProjectivePoint_def]
  let toPt : Fin 7 → PerpPoint SymplecticTwoPoint SymplecticTwoLine 0 := fun a ↦
    ⟨fanoPtFin a, (sympTwo_mem_pointBall_two_iff 0 _).mpr
      ((by decide : ∀ b : Fin 7, sympTwoForm 0 (fanoPtFin b) = true) a)⟩
  let ofPt : PerpPoint SymplecticTwoPoint SymplecticTwoLine 0 → Fin 7 :=
    fun p ↦ Classical.choose (mem_perpPoint_iff_exists_fanoPtFin p)
  have hofPt_spec : ∀ p, fanoPtFin (ofPt p) = p.1 :=
    fun p ↦ Classical.choose_spec (mem_perpPoint_iff_exists_fanoPtFin p)
  have hto_of : ∀ p, toPt (ofPt p) = p := fun p ↦ Subtype.ext (hofPt_spec p)
  have hof_id : ∀ a : Fin 7, ofPt (toPt a) = a :=
    fun a ↦ (by decide : Function.Injective fanoPtFin) (hofPt_spec (toPt a))
  let ofLn : PerpLine SymplecticTwoPoint SymplecticTwoLine 2 0 → Fin 7 :=
    fun ℓ ↦ Classical.choose (exists_fanoLineBool_of_perpLine ℓ)
  have hofLn_mem : ∀ p ℓ, p ∈ ℓ ↔ fanoInc (ofLn ℓ) (ofPt p) = true := fun p ℓ ↦ by
    dsimp [ofLn]; rw [(Classical.choose_spec (exists_fanoLineBool_of_perpLine ℓ)) p]
    simp [fanoInc, hofPt_spec p]
  have hofLn_inj : Function.Injective ofLn := fun ℓ₁ ℓ₂ heq ↦
    perpLine_ext fun p ↦ by rw [hofLn_mem p ℓ₁, hofLn_mem p ℓ₂, heq]
  have hinter_ex : ∀ j₁ j₂ : Fin 7, j₁ ≠ j₂ →
      ∃ a : Fin 7, fanoInc j₁ a = true ∧ fanoInc j₂ a = true := by decide
  have hjoin_ex : ∀ a₁ a₂ : Fin 7, a₁ ≠ a₂ →
      ∃ j : Fin 7, fanoInc j a₁ = true ∧ fanoInc j a₂ = true := by decide
  refine ⟨{
    exists_point := fun ℓ ↦ by
      obtain ⟨a, ha⟩ := (by decide : ∀ j : Fin 7, ∃ a : Fin 7, fanoInc j a = false) (ofLn ℓ)
      refine ⟨toPt a, ?_⟩; rw [hofLn_mem, hof_id, ha]; simp
    exists_line := fun p ↦ by
      obtain ⟨j, hj⟩ := (by decide : ∀ a : Fin 7, ∃ j : Fin 7, fanoInc j a = false) (ofPt p)
      refine ⟨fanoPerpLine j, ?_⟩; rw [mem_fanoPerpLine_iff, ← hofPt_spec p]
      change fanoInc j (ofPt p) = true → False; simp [hj]
    eq_or_eq := fun {p₁ p₂ ℓ₁ ℓ₂} h₁₁ h₂₁ h₁₂ h₂₂ ↦ by
      by_cases hℓ : ℓ₁ = ℓ₂
      · exact Or.inr hℓ
      · left
        have hle := (by decide : ∀ j₁ j₂ : Fin 7, j₁ ≠ j₂ →
          (Finset.univ.filter fun a : Fin 7 ↦ fanoInc j₁ a && fanoInc j₂ a).card ≤ 1)
          (ofLn ℓ₁) (ofLn ℓ₂) (fun h ↦ hℓ (hofLn_inj h))
        have hmem : ∀ p, p ∈ ℓ₁ → p ∈ ℓ₂ → ofPt p ∈ Finset.univ.filter fun a : Fin 7 ↦
            fanoInc (ofLn ℓ₁) a && fanoInc (ofLn ℓ₂) a := fun p h1 h2 ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Bool.and_eq_true _ _ |>.mpr ⟨(hofLn_mem p ℓ₁).mp h1, (hofLn_mem p ℓ₂).mp h2⟩⟩
        rw [← hto_of p₁, ← hto_of p₂,
          Finset.card_le_one.mp hle (ofPt p₁) (hmem p₁ h₁₁ h₁₂) (ofPt p₂) (hmem p₂ h₂₁ h₂₂)]
    mkPoint := fun {ℓ₁ ℓ₂} hℓ ↦
      toPt (Classical.choose (hinter_ex _ _ (fun h ↦ hℓ (hofLn_inj h))))
    mkPoint_ax := fun {ℓ₁ ℓ₂} hℓ ↦ by
      have ha := Classical.choose_spec (hinter_ex (ofLn ℓ₁) (ofLn ℓ₂) (fun h ↦ hℓ (hofLn_inj h)))
      rw [hofLn_mem, hof_id, hofLn_mem, hof_id]; exact ⟨ha.1, ha.2⟩
    mkLine := fun {p₁ p₂} hp ↦ fanoPerpLine (Classical.choose (hjoin_ex (ofPt p₁) (ofPt p₂)
      (fun h ↦ hp (by rw [← hto_of p₁, ← hto_of p₂, h]))))
    mkLine_ax := fun {p₁ p₂} hp ↦ by
      have hj := Classical.choose_spec (hjoin_ex (ofPt p₁) (ofPt p₂)
        (fun h ↦ hp (by rw [← hto_of p₁, ← hto_of p₂, h])))
      exact ⟨(mem_fanoPerpLine_iff p₁ _).mpr (hofPt_spec p₁ ▸ hj.1),
        (mem_fanoPerpLine_iff p₂ _).mpr (hofPt_spec p₂ ▸ hj.2)⟩
    exists_config := by
      have hm : ∀ a j, fanoInc j a = true → toPt a ∈ fanoPerpLine j :=
        fun a j h ↦ (mem_fanoPerpLine_iff (toPt a) j).mpr h
      have hnm : ∀ a j, fanoInc j a = false → toPt a ∉ fanoPerpLine j := fun a j h x ↦ by
        have hx' : fanoInc j a = true := (mem_fanoPerpLine_iff (toPt a) j).mp x
        simp [h] at hx'
      exact ⟨toPt 0, toPt 1, toPt 3, fanoPerpLine 2, fanoPerpLine 3, fanoPerpLine 4,
        hnm _ _ (by decide), hnm _ _ (by decide), hnm _ _ (by decide), hm _ _ (by decide),
        hm _ _ (by decide), hnm _ _ (by decide), hm _ _ (by decide), hnm _ _ (by decide)⟩ }⟩

end SymplecticTwoWitnesses

end Papers.arxiv_2511_07697
