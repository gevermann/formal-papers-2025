module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "Paths in graphs: bounded
   geometry and property A", arXiv:2511.15855, https://arxiv.org/abs/2511.15855. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15855.CycleSplicing
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Degree-Free BFS Unimodality Bounds (`arXiv:2511.15855`)

Section 2 of the cycle extraction machinery for V. Manuilov, *Paths in graphs: bounded geometry and
property A* (`arXiv:2511.15855`), proved under standard Lean axioms without any vertex-degree
bound:

1. **1-hop BFS unimodality bound**: `OneHopReachable`, `oneHopBound`,
   `card_gamma_verts_oneHop_le`.
2. **Multi-hop graph-distance bound**: `GraphDistLe`, `bfsBound`, `card_gamma_verts_dist_le`.
-/

public section

namespace Papers.arxiv_2511_15855

open scoped symmDiff

variable {V E : Type*}

/-! ## Section 2: Degree-Free BFS Unimodality Bounds -/

section BFSUnimodality

/-- `OneHopReachable γ D w x` holds when `x ∈ γ.1.support` is reachable from `w` by a simple path
of length `≤ D` whose internal vertices avoid `γ.1.support`. -/
def OneHopReachable {G : Graph V E} {v₀ v : V} (γ : EndpointSimplePath G v₀ v)
    (D : ℕ) (w x : V) : Prop :=
  x ∈ γ.1.support ∧
    ∃ p : G.Walk w x, p.IsPath ∧ p.length ≤ D ∧
      ∀ z ∈ p.support, z ∈ γ.1.support → z = w ∨ z = x

theorem oneHopReachable_def {G : Graph V E} {v₀ v : V} (γ : EndpointSimplePath G v₀ v)
    (D : ℕ) (w x : V) :
    OneHopReachable γ D w x =
      (x ∈ γ.1.support ∧
        ∃ p : G.Walk w x, p.IsPath ∧ p.length ≤ D ∧
          ∀ z ∈ p.support, z ∈ γ.1.support → z = w ∨ z = x) := by rfl

@[simp]
theorem oneHopReachable_iff {G : Graph V E} {v₀ v : V} {γ : EndpointSimplePath G v₀ v}
    {D : ℕ} {w x : V} :
    OneHopReachable γ D w x ↔
      x ∈ γ.1.support ∧
        ∃ p : G.Walk w x, p.IsPath ∧ p.length ≤ D ∧
          ∀ z ∈ p.support, z ∈ γ.1.support → z = w ∨ z = x := by rfl

/-- Explicit computable upper bound on the number of 1-hop reachable vertices on `γ` at distance
`≤ D` from any vertex `w`. -/
def oneHopBound (D : ℕ) : ℕ :=
  2 * (2 * D + 1) ^ D + 3

private def OneHopLen {G : Graph V E} {v₀ v : V} (γ : EndpointSimplePath G v₀ v)
    (w u : V) (k : ℕ) : Prop :=
  ∃ p : G.Walk w u, p.IsPath ∧ p.length = k ∧
    ∀ z ∈ p.support, z ∈ γ.1.support → z = w ∨ z = u

private def OneHopReach {G : Graph V E} {v₀ v : V} (γ : EndpointSimplePath G v₀ v)
    (D : ℕ) (w u : V) : Prop :=
  ∃ k, k ≤ D ∧ OneHopLen γ w u k

private lemma nil_isPath {G : Graph V E} {w : V} : (Graph.Walk.nil : G.Walk w w).IsPath :=
  (Graph.Walk.isPath_def _).mpr (by simp)

private lemma oneHopReach_self {G : Graph V E} {v₀ v : V} (γ : EndpointSimplePath G v₀ v)
    (D : ℕ) (w : V) : OneHopReach γ D w w :=
  ⟨0, Nat.zero_le D, Graph.Walk.nil, nil_isPath, Graph.Walk.length_nil, fun z hz _ ↦ by
    rw [Graph.Walk.support_nil, List.mem_singleton] at hz
    exact Or.inl hz⟩

private noncomputable def oneHopDep {G : Graph V E} {v₀ v : V} (γ : EndpointSimplePath G v₀ v)
    (D : ℕ) (w u : V) : ℕ := by
  classical
  exact if h : OneHopReach γ D w u then Nat.find h else 0

private lemma oneHopDep_self {G : Graph V E} {v₀ v : V} (γ : EndpointSimplePath G v₀ v)
    (D : ℕ) (w : V) : oneHopDep γ D w w = 0 := by
  classical
  unfold oneHopDep
  rw [dite_eq_left (oneHopReach_self γ D w)]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' _ ⟨Nat.zero_le D, Graph.Walk.nil,
    nil_isPath, Graph.Walk.length_nil, fun z hz _ ↦ by
      rw [Graph.Walk.support_nil, List.mem_singleton] at hz; exact Or.inl hz⟩)

private lemma oneHopDep_spec {G : Graph V E} {v₀ v : V} (γ : EndpointSimplePath G v₀ v)
    (D : ℕ) (w u : V) (h : OneHopReach γ D w u) :
    oneHopDep γ D w u ≤ D ∧ OneHopLen γ w u (oneHopDep γ D w u) := by
  classical
  unfold oneHopDep
  rw [dite_eq_left h]
  exact Nat.find_spec h

private lemma oneHopDep_le_of_len {G : Graph V E} {v₀ v : V} (γ : EndpointSimplePath G v₀ v)
    (D : ℕ) (w u : V) {k : ℕ} (hk : k ≤ D) (hlen : OneHopLen γ w u k) :
    oneHopDep γ D w u ≤ k := by
  classical
  have h : OneHopReach γ D w u := ⟨k, hk, hlen⟩
  unfold oneHopDep
  rw [dite_eq_left h]
  exact Nat.find_min' h ⟨hk, hlen⟩

private lemma exists_oneHopPar {G : Graph V E} {v₀ v : V} (γ : EndpointSimplePath G v₀ v)
    (D : ℕ) (w u : V) (h : OneHopReach γ D w u) (hu : u ≠ w) :
    ∃ (p_u : V) (e : E), G.IsLink e p_u u ∧ OneHopReach γ D w p_u ∧
      oneHopDep γ D w p_u + 1 = oneHopDep γ D w u ∧
      (p_u ∈ γ.1.support → p_u = w) := by
  classical
  obtain ⟨hd_le, p, hp, hplen, hp_av⟩ := oneHopDep_spec γ D w u h
  have hpos : 0 < p.length := by
    by_contra h0
    have h0' : p.length = 0 := by omega
    exact hu (Graph.Walk.eq_of_length_eq_zero h0').symm
  cases hrev : p.reverse with
  | nil =>
    have h0 : p.reverse.length = 0 := by rw [hrev, Graph.Walk.length_nil]
    rw [Graph.Walk.length_reverse] at h0
    omega
  | @cons _ p_u _ e hlink q =>
    let p' : G.Walk w p_u := q.reverse
    have hrev_path : (Graph.Walk.cons e hlink q).IsPath := by
      rw [← hrev]
      exact (Graph.Walk.isPath_reverse p).mpr hp
    have hq_cons := (Graph.Walk.isPath_cons e hlink q).mp hrev_path
    have hp'_path : p'.IsPath := (Graph.Walk.isPath_reverse q).mpr hq_cons.1
    have hp'_len : p'.length + 1 = oneHopDep γ D w u := by
      have h1 : p.reverse.length = p.length := by simp
      rw [hrev, Graph.Walk.length_cons, hplen] at h1
      simpa [p'] using h1
    have hp'_sub : ∀ z ∈ p'.support, z ∈ p.support ∧ z ≠ u := by
      intro z hz
      have hzq : z ∈ q.support := by simpa [p'] using hz
      have hzp_rev : z ∈ p.reverse.support := by
        rw [hrev, Graph.Walk.support_cons]
        exact List.mem_cons_of_mem u hzq
      exact ⟨by simpa using hzp_rev, fun hzu ↦ hq_cons.2 (hzu ▸ hzq)⟩
    have hp'_av : ∀ z ∈ p'.support, z ∈ γ.1.support → z = w := by
      intro z hz hzγ
      obtain ⟨hzp, hzne⟩ := hp'_sub z hz
      exact (hp_av z hzp hzγ).resolve_right hzne
    have hpu_av : p_u ∈ γ.1.support → p_u = w := fun hγ ↦ hp'_av p_u p'.end_mem_support hγ
    have hpu_len : OneHopLen γ w p_u p'.length :=
      ⟨p', hp'_path, rfl, fun z hz hzγ ↦ Or.inl (hp'_av z hz hzγ)⟩
    have hpu_reach : OneHopReach γ D w p_u := ⟨p'.length, by omega, hpu_len⟩
    have hdep_le : oneHopDep γ D w p_u ≤ p'.length :=
      oneHopDep_le_of_len γ D w p_u (by omega) hpu_len
    have hdep_ge : p'.length ≤ oneHopDep γ D w p_u := by
      by_contra hlt
      obtain ⟨_, r, hr, hrlen, hr_av⟩ := oneHopDep_spec γ D w p_u hpu_reach
      let r' : G.Walk w u := r.append hlink.symm.toWalk
      let rb : G.Walk w u := r'.bypass
      have hrb_len : rb.length ≤ p'.length := by
        have h1 : rb.length ≤ r'.length := r'.length_bypass_le_length
        have h2 : r'.length = r.length + 1 := by
          simp [r', Graph.Walk.length_append, Graph.IsLink.length_toWalk]
        omega
      have hrb_av : ∀ z ∈ rb.support, z ∈ γ.1.support → z = w ∨ z = u := by
        intro z hz hzγ
        have hzr' : z ∈ r'.support := r'.support_bypass_subset_support hz
        rcases (mem_support_append r hlink.symm.toWalk z).mp hzr' with hzr | hze
        · rcases hr_av z hzr hzγ with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inl (hpu_av hzγ)
        · rw [Graph.IsLink.support_toWalk, List.mem_cons, List.mem_singleton] at hze
          rcases hze with rfl | rfl
          · exact Or.inl (hpu_av hzγ)
          · exact Or.inr rfl
      have hmin := oneHopDep_le_of_len γ D w u (by omega) ⟨rb, r'.bypass_isPath, rfl, hrb_av⟩
      omega
    exact ⟨p_u, e, hlink.symm, hpu_reach, by omega, hpu_av⟩

private noncomputable def oneHopPar {G : Graph V E} {v₀ v : V} (γ : EndpointSimplePath G v₀ v)
    (D : ℕ) (w u : V) : V := by
  classical
  exact if h : OneHopReach γ D w u ∧ u ≠ w then
    Classical.choose (exists_oneHopPar γ D w u h.1 h.2)
  else w

private lemma oneHopPar_spec {G : Graph V E} {v₀ v : V} (γ : EndpointSimplePath G v₀ v)
    (D : ℕ) (w u : V) (h : OneHopReach γ D w u) (hu : u ≠ w) :
    ∃ e, G.IsLink e (oneHopPar γ D w u) u ∧
      OneHopReach γ D w (oneHopPar γ D w u) ∧
      oneHopDep γ D w (oneHopPar γ D w u) + 1 = oneHopDep γ D w u ∧
      (oneHopPar γ D w u ∈ γ.1.support → oneHopPar γ D w u = w) := by
  classical
  unfold oneHopPar
  rw [dite_eq_left ⟨h, hu⟩]
  exact Classical.choose_spec (exists_oneHopPar γ D w u h hu)

private noncomputable def ancPathAux {G : Graph V E} {v₀ v : V} (γ : EndpointSimplePath G v₀ v)
    (D : ℕ) (w : V) : (d : ℕ) → ∀ u : V, OneHopReach γ D w u → oneHopDep γ D w u = d → G.Walk w u
  | 0, u, h, hd => by
      have huw : u = w := by
        by_contra hne
        obtain ⟨_, _, _, hdep, _⟩ := oneHopPar_spec γ D w u h hne
        omega
      exact huw ▸ Graph.Walk.nil
  | d + 1, u, h, hd => by
      have hne : u ≠ w := by
        rintro rfl
        rw [oneHopDep_self] at hd
        omega
      have hspec := oneHopPar_spec γ D w u h hne
      let e := Classical.choose hspec
      have he := Classical.choose_spec hspec
      exact (ancPathAux γ D w d (oneHopPar γ D w u) he.2.1 (by omega)).append he.1.toWalk

private lemma ancPathAux_spec {G : Graph V E} {v₀ v : V} (γ : EndpointSimplePath G v₀ v)
    (D : ℕ) (w : V) :
    ∀ (d : ℕ) (u : V) (h : OneHopReach γ D w u) (hd : oneHopDep γ D w u = d),
      let P := ancPathAux γ D w d u h hd
      P.IsPath ∧ P.length = d ∧
      (∀ z ∈ P.support, OneHopReach γ D w z ∧ oneHopDep γ D w z ≤ d ∧
        (z ≠ w → oneHopPar γ D w z ∈ P.support) ∧
        (z ≠ u → z ∈ γ.1.support → z = w)) := by
  intro d
  induction d with
  | zero =>
    intro u h hd
    have huw : u = w := by
      by_contra hne
      obtain ⟨_, _, _, hdep, _⟩ := oneHopPar_spec γ D w u h hne
      omega
    rcases huw with rfl
    refine ⟨by simp [ancPathAux], by simp [ancPathAux], fun z hz ↦ ?_⟩
    have hzw : z = u := by simpa [ancPathAux] using hz
    rcases hzw with rfl
    exact ⟨oneHopReach_self γ D z, by rw [oneHopDep_self], fun hne ↦ absurd rfl hne,
      fun hne _ ↦ absurd rfl hne⟩
  | succ d ih =>
    intro u h hd
    have hne : u ≠ w := by
      rintro rfl
      rw [oneHopDep_self] at hd
      omega
    set hspec := oneHopPar_spec γ D w u h hne
    have he := Classical.choose_spec hspec
    set pu := oneHopPar γ D w u
    have hpu_dep : oneHopDep γ D w pu = d := by omega
    set Q := ancPathAux γ D w d pu he.2.1 hpu_dep
    have hQ := ih pu he.2.1 hpu_dep
    have hP_eq : ancPathAux γ D w (d + 1) u h hd = Q.append he.1.toWalk := by
      simp [ancPathAux, Q, pu]
    have hu_not_Q : u ∉ Q.support := fun huQ ↦ by
      have := (hQ.2.2 u huQ).2.1
      omega
    have hlink_path : he.1.toWalk.IsPath := by
      rw [Graph.IsLink.toWalk_eq_cons, Graph.Walk.isPath_cons]
      refine ⟨nil_isPath, ?_⟩
      rw [Graph.Walk.support_nil, List.mem_singleton]
      intro heq
      change pu = u at heq
      rw [heq] at hpu_dep
      omega
    have hP_path : (Q.append he.1.toWalk).IsPath := by
      refine walk_append_isPath_of_inter_eq hQ.1 hlink_path fun z hzQ hzl ↦ ?_
      rw [Graph.IsLink.support_toWalk, List.mem_cons, List.mem_singleton] at hzl
      exact hzl.resolve_right (fun hzu ↦ hu_not_Q (hzu ▸ hzQ))
    have hP_len : (Q.append he.1.toWalk).length = d + 1 := by
      rw [Graph.Walk.length_append, hQ.2.1, Graph.IsLink.length_toWalk]
    rw [hP_eq]
    refine ⟨hP_path, hP_len, fun z hz ↦ ?_⟩
    rcases (mem_support_append Q he.1.toWalk z).mp hz with hzQ | hzl
    · obtain ⟨hzR, hzD, hzPar, hzAv⟩ := hQ.2.2 z hzQ
      refine ⟨hzR, by omega,
        fun hzw ↦ (mem_support_append Q he.1.toWalk _).mpr (Or.inl (hzPar hzw)), fun _ hzγ ↦ ?_⟩
      by_cases hzpu : z = pu
      · rcases hzpu with rfl
        exact he.2.2.2 hzγ
      · exact hzAv hzpu hzγ
    · rw [Graph.IsLink.support_toWalk, List.mem_cons, List.mem_singleton] at hzl
      rcases hzl with rfl | rfl
      · obtain ⟨hzR, hzD, hzPar, _⟩ := hQ.2.2 pu Q.end_mem_support
        exact ⟨hzR, by omega,
          fun hzw ↦ (mem_support_append Q he.1.toWalk _).mpr (Or.inl (hzPar hzw)),
          fun _ hzγ ↦ he.2.2.2 hzγ⟩
      · exact ⟨h, by omega,
          fun _ ↦ (mem_support_append Q he.1.toWalk _).mpr (Or.inl Q.end_mem_support),
          fun hne' _ ↦ absurd rfl hne'⟩

private lemma ancPathAux_pathPos_eq_dep [DecidableEq V] {G : Graph V E} {v₀ v : V}
    (γ : EndpointSimplePath G v₀ v) (D : ℕ) (w : V) :
    ∀ (d : ℕ) (u : V) (h : OneHopReach γ D w u) (hd : oneHopDep γ D w u = d)
      {z : V}, z ∈ (ancPathAux γ D w d u h hd).support →
      pathPos (ancPathAux γ D w d u h hd) z = oneHopDep γ D w z := by
  intro d
  induction d with
  | zero =>
    intro u h hd z hz
    have huw : u = w := by
      by_contra hne
      obtain ⟨_, _, _, hdep, _⟩ := oneHopPar_spec γ D w u h hne
      omega
    rcases huw with rfl
    have hzw : z = u := by simpa [ancPathAux] using hz
    rcases hzw with rfl
    rw [oneHopDep_self]
    exact pathPos_start _
  | succ d ih =>
    intro u h hd z hz
    have hne : u ≠ w := by
      rintro rfl
      rw [oneHopDep_self] at hd
      omega
    set hspec := oneHopPar_spec γ D w u h hne
    have he := Classical.choose_spec hspec
    set pu := oneHopPar γ D w u
    have hpu_dep : oneHopDep γ D w pu = d := by omega
    set Q := ancPathAux γ D w d pu he.2.1 hpu_dep
    have hQ := ancPathAux_spec γ D w d pu he.2.1 hpu_dep
    have hP_spec := ancPathAux_spec γ D w (d + 1) u h hd
    have hP_eq : ancPathAux γ D w (d + 1) u h hd = Q.append he.1.toWalk := by
      simp [ancPathAux, Q, pu]
    have hsup : (ancPathAux γ D w (d + 1) u h hd).support = Q.support ++ [u] := by
      rw [hP_eq, Graph.Walk.support_append, Graph.IsLink.support_toWalk]
      rfl
    by_cases hzu : z = u
    · subst hzu
      rw [pathPos_end hP_spec.1, hP_spec.2.1, hd]
    · have hzQ : z ∈ Q.support := by
        rw [hsup, List.mem_append, List.mem_singleton] at hz
        exact hz.resolve_right hzu
      have hltQ := pathPos_lt_length_support hzQ
      have hltP : pathPos Q z < (ancPathAux γ D w (d + 1) u h hd).support.length := by
        rw [hsup, List.length_append]; omega
      have hget : (ancPathAux γ D w (d + 1) u h hd).support[pathPos Q z]'hltP = z := by
        have h1 : (ancPathAux γ D w (d + 1) u h hd).support[pathPos Q z]'hltP =
            (Q.support ++ [u])[pathPos Q z]'(hsup ▸ hltP) := by simp [hsup]
        rw [h1, List.getElem_append_left hltQ]
        exact getElem_support_pathPos hzQ
      have hpos := pathPos_getElem_support hP_spec.1 (pathPos Q z) hltP
      rw [hget] at hpos
      rw [hpos, ih pu he.2.1 hpu_dep hzQ]

private lemma ancPathAux_iter_par_eq_child {G : Graph V E} {v₀ v : V}
    (γ : EndpointSimplePath G v₀ v) (D : ℕ) (w : V)
    {d : ℕ} {x : V} (hx : OneHopReach γ D w x) (hxd : oneHopDep γ D w x = d)
    {u c : V} (hc : c ∈ (ancPathAux γ D w d x hx hxd).support)
    (hc_ne : c ≠ w) (hc_par : oneHopPar γ D w c = u) :
    ∀ (m : ℕ) (z : V), z ∈ (ancPathAux γ D w d x hx hxd).support →
      oneHopDep γ D w z = oneHopDep γ D w u + 1 + m →
      (oneHopPar γ D w)^[m] z = c := by
  classical
  have hP := ancPathAux_spec γ D w d x hx hxd
  have hc_dep : oneHopDep γ D w c = oneHopDep γ D w u + 1 := by
    obtain ⟨_, _, _, h1, _⟩ := oneHopPar_spec γ D w c (hP.2.2 c hc).1 hc_ne
    rw [hc_par] at h1
    omega
  intro m
  induction m with
  | zero =>
    intro z hz hzd
    have hpos_z := ancPathAux_pathPos_eq_dep γ D w d x hx hxd hz
    have hpos_c := ancPathAux_pathPos_eq_dep γ D w d x hx hxd hc
    simp only [Function.iterate_zero, id_eq]
    exact eq_of_pathPos_eq hz hc (by omega)
  | succ m ih =>
    intro z hz hzd
    have hz_ne : z ≠ w := by
      rintro rfl
      rw [oneHopDep_self] at hzd
      omega
    have hz_par_mem : oneHopPar γ D w z ∈ (ancPathAux γ D w d x hx hxd).support :=
      (hP.2.2 z hz).2.2.1 hz_ne
    have hz_par_dep : oneHopDep γ D w (oneHopPar γ D w z) = oneHopDep γ D w u + 1 + m := by
      obtain ⟨_, _, _, h1, _⟩ := oneHopPar_spec γ D w z (hP.2.2 z hz).1 hz_ne
      omega
    rw [Function.iterate_succ_apply]
    exact ih (oneHopPar γ D w z) hz_par_mem hz_par_dep

/-- Core tree-unimodality bound for any subset `T ⊆ γ.1.support` of 1-hop reachable vertices from
`w` whose pairwise `γ`-subpaths avoid `w`. -/
private lemma card_oneHop_side_le [DecidableEq V] [DecidableEq E]
    {G : Graph V E} [G.Loopless] (hG : HasControlledCycles G) {v₀ v : V}
    (γ : EndpointSimplePath G v₀ v) (D : ℕ) (w : V) (T : Finset V)
    (hT_sub : ∀ x ∈ T, OneHopReachable γ D w x)
    (hw_not : w ∉ T)
    (hw_avoid : ∀ a ∈ T, ∀ b ∈ T,
      ∀ (ha : a ∈ γ.1.support) (hb : b ∈ γ.1.support) (hab : pathPos γ.1 a < pathPos γ.1 b),
        w ∉ (pathSubpath γ.1 γ.2 ha hb (le_of_lt hab)).support) :
    T.card ≤ (2 * D + 1) ^ D := by
  classical
  have hT_reach : ∀ x ∈ T, OneHopReach γ D w x := fun x hx ↦ by
    obtain ⟨_, p, hp, hlen, hav⟩ := oneHopReachable_iff.mp (hT_sub x hx)
    exact ⟨p.length, hlen, p, hp, rfl, hav⟩
  let anc : ∀ x ∈ T, G.Walk w x := fun x hx ↦
    ancPathAux γ D w (oneHopDep γ D w x) x (hT_reach x hx) rfl
  let V_fin : Finset V :=
    insert w (T.attach.biUnion fun x ↦ (anc x.1 x.2).support.toFinset)
  have hT_le_V : T.card ≤ V_fin.card := by
    refine Finset.card_le_card fun x hx ↦ ?_
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, ?_⟩)
    exact List.mem_toFinset.mpr (anc x hx).end_mem_support
  have hV_reach : ∀ u ∈ V_fin, OneHopReach γ D w u := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact oneHopReach_self γ D u
    · obtain ⟨⟨x, hx⟩, -, hux⟩ := Finset.mem_biUnion.mp hu'
      exact ((ancPathAux_spec γ D w _ x (hT_reach x hx) rfl).2.2 u (List.mem_toFinset.mp hux)).1
  have hV_dep_le : ∀ u ∈ V_fin, oneHopDep γ D w u ≤ D := fun u hu ↦
    (oneHopDep_spec γ D w u (hV_reach u hu)).1
  have hV_par : ∀ u ∈ V_fin, u ≠ w →
      oneHopPar γ D w u ∈ V_fin ∧ oneHopDep γ D w (oneHopPar γ D w u) + 1 = oneHopDep γ D w u := by
    intro u hu hne
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact absurd rfl hne
    · obtain ⟨⟨x, hx⟩, -, hux⟩ := Finset.mem_biUnion.mp hu'
      have hux' : u ∈ (anc x hx).support := List.mem_toFinset.mp hux
      have hsp := (ancPathAux_spec γ D w _ x (hT_reach x hx) rfl).2.2 u hux'
      obtain ⟨_, _, _, hdep, _⟩ := oneHopPar_spec γ D w u hsp.1 hne
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨⟨x, hx⟩, Finset.mem_attach _ _, List.mem_toFinset.mpr (hsp.2.2.1 hne)⟩), hdep⟩
  have hchild : ∀ u ∈ V_fin,
      (V_fin.filter fun c ↦ c ≠ w ∧ oneHopPar γ D w c = u).card ≤ 2 * D := by
    intro u hu
    set Cu := V_fin.filter fun c ↦ c ≠ w ∧ oneHopPar γ D w c = u
    have hCu_ex : ∀ c ∈ Cu, ∃ x : V, ∃ hx : x ∈ T, c ∈ (anc x hx).support := by
      intro c hc
      obtain ⟨hcV, hc_ne, _⟩ := Finset.mem_filter.mp hc
      rcases Finset.mem_insert.mp hcV with rfl | hc'
      · exact absurd rfl hc_ne
      · obtain ⟨⟨x, hx⟩, -, hcx⟩ := Finset.mem_biUnion.mp hc'
        exact ⟨x, hx, List.mem_toFinset.mp hcx⟩
    let rep : Cu → V := fun c ↦ Classical.choose (hCu_ex c.1 c.2)
    have hrep_T : ∀ c : Cu, rep c ∈ T := fun c ↦
      (Classical.choose_spec (hCu_ex c.1 c.2)).1
    have hrep_mem : ∀ c : Cu, c.1 ∈ (anc (rep c) (hrep_T c)).support := fun c ↦
      (Classical.choose_spec (hCu_ex c.1 c.2)).2
    have hu_mem_anc : ∀ c : Cu, u ∈ (anc (rep c) (hrep_T c)).support := fun c ↦ by
      have hc_spec := Finset.mem_filter.mp c.2
      have hsp := (ancPathAux_spec γ D w _ (rep c) (hT_reach (rep c) (hrep_T c)) rfl).2.2
        c.1 (hrep_mem c)
      rw [← hc_spec.2.2]
      exact hsp.2.2.1 hc_spec.2.1
    let P : ∀ c : Cu, G.Walk u (rep c) := fun c ↦
      (anc (rep c) (hrep_T c)).dropUntil u (hu_mem_anc c)
    have hP_path : ∀ c : Cu, (P c).IsPath := fun c ↦
      (ancPathAux_spec γ D w _ (rep c) (hT_reach (rep c) (hrep_T c)) rfl).1.dropUntil _
    have hP_len : ∀ c : Cu, (P c).length = oneHopDep γ D w (rep c) - oneHopDep γ D w u := fun c ↦ by
      have hA := ancPathAux_spec γ D w _ (rep c) (hT_reach (rep c) (hrep_T c)) rfl
      rw [length_dropUntil_eq_sub_pathPos hA.1 (hu_mem_anc c), hA.2.1,
        ancPathAux_pathPos_eq_dep γ D w _ (rep c) (hT_reach (rep c) (hrep_T c)) rfl (hu_mem_anc c)]
    have hP_pos : ∀ c : Cu, 1 ≤ (P c).length := fun c ↦ by
      have hc_spec := Finset.mem_filter.mp c.2
      have hsp := (ancPathAux_spec γ D w _ (rep c) (hT_reach (rep c) (hrep_T c)) rfl).2.2
        c.1 (hrep_mem c)
      obtain ⟨_, _, _, hc_dep, _⟩ := oneHopPar_spec γ D w c.1 hsp.1 hc_spec.2.1
      rw [hc_spec.2.2] at hc_dep
      rw [hP_len c]
      omega
    have hP_le : ∀ c : Cu, (P c).length ≤ D := fun c ↦ by
      rw [hP_len c]
      have h1 := (oneHopDep_spec γ D w (rep c) (hT_reach (rep c) (hrep_T c))).1
      omega
    have hP_disj : ∀ c₁ c₂ : Cu, c₁ ≠ c₂ →
        ∀ z, z ∈ (P c₁).support → z ∈ (P c₂).support → z = u := by
      intro c₁ c₂ hne z hz₁ hz₂
      by_contra hzu
      have hA₁ := ancPathAux_spec γ D w _ (rep c₁) (hT_reach (rep c₁) (hrep_T c₁)) rfl
      have hA₂ := ancPathAux_spec γ D w _ (rep c₂) (hT_reach (rep c₂) (hrep_T c₂)) rfl
      obtain ⟨hz₁_anc, hge₁⟩ := (mem_support_dropUntil_iff hA₁.1 (hu_mem_anc c₁)).mp hz₁
      obtain ⟨hz₂_anc, hge₂⟩ := (mem_support_dropUntil_iff hA₂.1 (hu_mem_anc c₂)).mp hz₂
      have hpos_z₁ := ancPathAux_pathPos_eq_dep γ D w _ _ _ rfl hz₁_anc
      have hpos_u₁ := ancPathAux_pathPos_eq_dep γ D w _ _ _ rfl (hu_mem_anc c₁)
      have hlt_dep : oneHopDep γ D w u < oneHopDep γ D w z := by
        have hne_pos : pathPos (anc (rep c₁) (hrep_T c₁)) z ≠
            pathPos (anc (rep c₁) (hrep_T c₁)) u :=
          fun h ↦ hzu (eq_of_pathPos_eq hz₁_anc (hu_mem_anc c₁) h)
        dsimp only [anc] at hge₁ hne_pos
        omega
      let m := oneHopDep γ D w z - oneHopDep γ D w u - 1
      have hm : oneHopDep γ D w z = oneHopDep γ D w u + 1 + m := by omega
      have h1 := ancPathAux_iter_par_eq_child γ D w (hT_reach (rep c₁) (hrep_T c₁)) rfl
        (hrep_mem c₁) (Finset.mem_filter.mp c₁.2).2.1 (Finset.mem_filter.mp c₁.2).2.2 m z hz₁_anc hm
      have h2 := ancPathAux_iter_par_eq_child γ D w (hT_reach (rep c₂) (hrep_T c₂)) rfl
        (hrep_mem c₂) (Finset.mem_filter.mp c₂.2).2.1 (Finset.mem_filter.mp c₂.2).2.2 m z hz₂_anc hm
      exact hne (Subtype.ext (h1.symm.trans h2))
    have hrep_inj : Function.Injective rep := by
      intro c₁ c₂ heq
      by_contra hne
      have hmem₁ : rep c₁ ∈ (P c₁).support := (P c₁).end_mem_support
      have hmem₂ : rep c₁ ∈ (P c₂).support := by
        rw [heq]
        exact (P c₂).end_mem_support
      have hu_eq : rep c₁ = u := hP_disj c₁ c₂ hne (rep c₁) hmem₁ hmem₂
      have hpos := hP_pos c₁
      rw [hP_len c₁, hu_eq] at hpos
      omega
    have hP_av : ∀ (c : Cu) (z : V), z ∈ (P c).support → z ∈ γ.1.support → z = w ∨ z = rep c := by
      intro c z hz hzγ
      have hz_anc := (anc (rep c) (hrep_T c)).support_dropUntil_subset_support (hu_mem_anc c) hz
      by_cases hzr : z = rep c
      · exact Or.inr hzr
      · exact Or.inl (((ancPathAux_spec γ D w _ (rep c) (hT_reach (rep c) (hrep_T c)) rfl).2.2
          z hz_anc).2.2.2 hzr hzγ)
    let imgPos : Finset ℕ := Cu.attach.image fun c ↦ pathPos γ.1 (rep c)
    have hpos_inj : Set.InjOn (fun c : Cu ↦ pathPos γ.1 (rep c)) (Cu.attach : Set Cu) := by
      intro c₁ _ c₂ _ h
      have h1 : rep c₁ ∈ γ.1.support := (oneHopReachable_iff.mp (hT_sub (rep c₁) (hrep_T c₁))).1
      have h2 : rep c₂ ∈ γ.1.support := (oneHopReachable_iff.mp (hT_sub (rep c₂) (hrep_T c₂))).1
      exact hrep_inj (eq_of_pathPos_eq h1 h2 h)
    have hcard_eq : imgPos.card = Cu.card := by
      rw [Finset.card_image_of_injOn hpos_inj, Finset.card_attach]
    let ePos : Fin Cu.card ↪o ℕ := imgPos.orderEmbOfFin hcard_eq
    have hex_c : ∀ i : Fin Cu.card, ∃ c : Cu, pathPos γ.1 (rep c) = ePos i := fun i ↦ by
      have hmem : ePos i ∈ imgPos := Finset.orderEmbOfFin_mem imgPos hcard_eq i
      obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hmem
      exact ⟨c, hc⟩
    let cOrd : Fin Cu.card → Cu := fun i ↦ Classical.choose (hex_c i)
    have hcOrd_pos : ∀ i : Fin Cu.card, pathPos γ.1 (rep (cOrd i)) = ePos i := fun i ↦
      Classical.choose_spec (hex_c i)
    have hcOrd_strict : ∀ {i j : Fin Cu.card}, i < j →
        pathPos γ.1 (rep (cOrd i)) < pathPos γ.1 (rep (cOrd j)) := by
      intro i j hij
      rw [hcOrd_pos i, hcOrd_pos j]
      exact ePos.strictMono hij
    have hcOrd_inj : Function.Injective cOrd := fun i j hij ↦ by
      have h : ePos i = ePos j := by rw [← hcOrd_pos i, ← hcOrd_pos j, hij]
      exact ePos.injective h
    refine card_le_of_strict_unimodal (ℓ := fun i : Fin Cu.card ↦ (P (cOrd i)).length)
      (fun i ↦ hP_pos (cOrd i)) (fun i ↦ hP_le (cOrd i)) ?_
    intro a b c hab hbc
    let xa := rep (cOrd a)
    let xb := rep (cOrd b)
    let xc := rep (cOrd c)
    have hxaγ : xa ∈ γ.1.support := (oneHopReachable_iff.mp (hT_sub xa (hrep_T (cOrd a)))).1
    have hxbγ : xb ∈ γ.1.support := (oneHopReachable_iff.mp (hT_sub xb (hrep_T (cOrd b)))).1
    have hxcγ : xc ∈ γ.1.support := (oneHopReachable_iff.mp (hT_sub xc (hrep_T (cOrd c)))).1
    have hpos_ab : pathPos γ.1 xa < pathPos γ.1 xb := hcOrd_strict hab
    have hpos_bc : pathPos γ.1 xb < pathPos γ.1 xc := hcOrd_strict hbc
    let γab : G.Walk xa xb := pathSubpath γ.1 γ.2 hxaγ hxbγ (le_of_lt hpos_ab)
    let γbc : G.Walk xb xc := pathSubpath γ.1 γ.2 hxbγ hxcγ (le_of_lt hpos_bc)
    have hw_not_ab : w ∉ γab.support := hw_avoid xa (hrep_T _) xb (hrep_T _) hxaγ hxbγ hpos_ab
    have hw_not_bc : w ∉ γbc.support := hw_avoid xb (hrep_T _) xc (hrep_T _) hxbγ hxcγ hpos_bc
    have hγab_path : γab.IsPath := pathSubpath_isPath γ.2 hxaγ hxbγ (le_of_lt hpos_ab)
    have hγbc_path : γbc.IsPath := pathSubpath_isPath γ.2 hxbγ hxcγ (le_of_lt hpos_bc)
    have hP_inter_ab : ∀ i : Fin Cu.card, ∀ z ∈ (P (cOrd i)).support, z ∈ γab.support →
        z = rep (cOrd i) := by
      intro i z hzP hzab
      have hzγ : z ∈ γ.1.support := ((mem_support_pathSubpath_iff γ.2 hxaγ hxbγ _).mp hzab).1
      exact (hP_av (cOrd i) z hzP hzγ).resolve_left (fun hzw ↦ hw_not_ab (hzw ▸ hzab))
    have hP_inter_bc : ∀ i : Fin Cu.card, ∀ z ∈ (P (cOrd i)).support, z ∈ γbc.support →
        z = rep (cOrd i) := by
      intro i z hzP hzbc
      have hzγ : z ∈ γ.1.support := ((mem_support_pathSubpath_iff γ.2 hxbγ hxcγ _).mp hzbc).1
      exact (hP_av (cOrd i) z hzP hzγ).resolve_left (fun hzw ↦ hw_not_bc (hzw ▸ hzbc))
    let q₁ : G.Walk u xb := P (cOrd b)
    let q₂ : G.Walk u xb := (P (cOrd a)).append γab
    let q₃ : G.Walk u xb := (P (cOrd c)).append γbc.reverse
    have hq₁ : q₁.IsPath := hP_path (cOrd b)
    have hq₂ : q₂.IsPath :=
      walk_append_isPath_of_inter_eq (hP_path (cOrd a)) hγab_path (hP_inter_ab a)
    have hq₃ : q₃.IsPath := by
      refine walk_append_isPath_of_inter_eq (hP_path (cOrd c))
        ((Graph.Walk.isPath_reverse _).mpr hγbc_path)
        (fun z hzP hzbc ↦ hP_inter_bc c z hzP (by simpa using hzbc))
    have hab_ne : cOrd a ≠ cOrd b := fun h ↦ absurd (hcOrd_inj h) (ne_of_lt hab)
    have hbc_ne : cOrd b ≠ cOrd c := fun h ↦ absurd (hcOrd_inj h) (ne_of_lt hbc)
    have hac_ne : cOrd a ≠ cOrd c := fun h ↦ absurd (hcOrd_inj h) (ne_of_lt (lt_trans hab hbc))
    have hsub_ab_bc : ({z : V | z ∈ γab.support ∧ z ∈ γbc.support}).Subsingleton := by
      intro x hx y hy
      have hx1 := (mem_support_pathSubpath_iff γ.2 hxaγ hxbγ _).mp hx.1
      have hx2 := (mem_support_pathSubpath_iff γ.2 hxbγ hxcγ _).mp hx.2
      have hy1 := (mem_support_pathSubpath_iff γ.2 hxaγ hxbγ _).mp hy.1
      have hy2 := (mem_support_pathSubpath_iff γ.2 hxbγ hxcγ _).mp hy.2
      exact eq_of_pathPos_eq hx1.1 hy1.1 (by omega)
    have h12_int : q₁.InternallyDisjoint q₂ := by
      rw [Graph.Walk.internallyDisjoint_def]
      intro z hz₁ hz₂
      rcases (mem_support_append (P (cOrd a)) γab z).mp hz₂ with hzPa | hzab
      · exact Or.inl (hP_disj (cOrd b) (cOrd a) hab_ne.symm z hz₁ hzPa)
      · exact Or.inr (hP_inter_ab b z hz₁ hzab)
    have h13_int : q₁.InternallyDisjoint q₃ := by
      rw [Graph.Walk.internallyDisjoint_def]
      intro z hz₁ hz₃
      rcases (mem_support_append (P (cOrd c)) γbc.reverse z).mp hz₃ with hzPc | hzbc
      · exact Or.inl (hP_disj (cOrd b) (cOrd c) hbc_ne z hz₁ hzPc)
      · exact Or.inr (hP_inter_bc b z hz₁ (by simpa using hzbc))
    have h23_int : q₂.InternallyDisjoint q₃ := by
      rw [Graph.Walk.internallyDisjoint_def]
      intro z hz₂ hz₃
      rcases (mem_support_append (P (cOrd a)) γab z).mp hz₂ with hzPa | hzab
      · rcases (mem_support_append (P (cOrd c)) γbc.reverse z).mp hz₃ with hzPc | hzbc
        · exact Or.inl (hP_disj (cOrd a) (cOrd c) hac_ne z hzPa hzPc)
        · exfalso
          have hza : z = xa := hP_inter_bc a z hzPa (by simpa using hzbc)
          have h1 := ((mem_support_pathSubpath_iff γ.2 hxbγ hxcγ _).mp (by simpa using hzbc)).2.1
          rw [hza] at h1
          omega
      · rcases (mem_support_append (P (cOrd c)) γbc.reverse z).mp hz₃ with hzPc | hzbc
        · exfalso
          have hzc : z = xc := hP_inter_ab c z hzPc hzab
          have h1 := ((mem_support_pathSubpath_iff γ.2 hxaγ hxbγ _).mp hzab).2.2
          rw [hzc] at h1
          omega
        · have hz1 := (mem_support_pathSubpath_iff γ.2 hxaγ hxbγ _).mp hzab
          have hz2 := (mem_support_pathSubpath_iff γ.2 hxbγ hxcγ _).mp (by simpa using hzbc)
          exact Or.inr (eq_of_pathPos_eq hz1.1 hxbγ (by omega))
    have hdisj_PP : ∀ i j : Fin Cu.card, i ≠ j → (P (cOrd i)).edges.Disjoint (P (cOrd j)).edges :=
      fun i j hij ↦ edges_disjoint_of_support_inter_subsingleton fun x hx y hy ↦ by
        have h1 := hP_disj (cOrd i) (cOrd j) (fun h ↦ hij (hcOrd_inj h)) x hx.1 hx.2
        have h2 := hP_disj (cOrd i) (cOrd j) (fun h ↦ hij (hcOrd_inj h)) y hy.1 hy.2
        exact h1.trans h2.symm
    have hdisj_Pab : ∀ i : Fin Cu.card, (P (cOrd i)).edges.Disjoint γab.edges := fun i ↦
      edges_disjoint_of_support_inter_subsingleton fun x hx y hy ↦
        (hP_inter_ab i x hx.1 hx.2).trans (hP_inter_ab i y hy.1 hy.2).symm
    have hdisj_Pbc : ∀ i : Fin Cu.card, (P (cOrd i)).edges.Disjoint γbc.reverse.edges := fun i ↦
      edges_disjoint_of_support_inter_subsingleton fun x hx y hy ↦
        (hP_inter_bc i x hx.1 (by simpa using hx.2)).trans
          (hP_inter_bc i y hy.1 (by simpa using hy.2)).symm
    have hdisj_ab_bc : γab.edges.Disjoint γbc.reverse.edges :=
      edges_disjoint_of_support_inter_subsingleton fun x hx y hy ↦
        hsub_ab_bc ⟨hx.1, by simpa using hx.2⟩ ⟨hy.1, by simpa using hy.2⟩
    have h12_e : q₁.edges.Disjoint q₂.edges := by
      intro e he₁ he₂
      rw [Graph.Walk.edges_append, List.mem_append] at he₂
      rcases he₂ with hePa | heab
      · exact hdisj_PP b a (ne_of_gt hab) he₁ hePa
      · exact hdisj_Pab b he₁ heab
    have h13_e : q₁.edges.Disjoint q₃.edges := by
      intro e he₁ he₃
      rw [Graph.Walk.edges_append, List.mem_append] at he₃
      rcases he₃ with hePc | hebc
      · exact hdisj_PP b c (ne_of_lt hbc) he₁ hePc
      · exact hdisj_Pbc b he₁ hebc
    have h23_e : q₂.edges.Disjoint q₃.edges := by
      intro e he₂ he₃
      rw [Graph.Walk.edges_append, List.mem_append] at he₂ he₃
      rcases he₂ with hePa | heab
      · rcases he₃ with hePc | hebc
        · exact hdisj_PP a c (ne_of_lt (lt_trans hab hbc)) hePa hePc
        · exact hdisj_Pbc a hePa hebc
      · rcases he₃ with hePc | hebc
        · exact (hdisj_Pab c) hePc heab
        · exact hdisj_ab_bc heab hebc
    have hu_ne_xb : u ≠ xb := by
      intro heq
      have hpos := hP_pos (cOrd b)
      dsimp only [xb] at heq
      rw [hP_len (cOrd b), ← heq] at hpos
      omega
    have hq₁_pos : 0 < q₁.length := hP_pos (cOrd b)
    have hu_vtx : u ∈ G.vertexSet :=
      q₁.support_subset_vertexSet_of_pos hq₁_pos u q₁.start_mem_support
    have hxb_vtx : xb ∈ G.vertexSet :=
      q₁.support_subset_vertexSet_of_pos hq₁_pos xb q₁.end_mem_support
    let T_theta : ThetaSubgraph G :=
      { v₁ := u
        v₂ := xb
        v₁_mem := hu_vtx
        v₂_mem := hxb_vtx
        ne_poles := hu_ne_xb
        γ₁ := q₁
        γ₂ := q₂
        γ₃ := q₃
        isPath₁ := hq₁
        isPath₂ := hq₂
        isPath₃ := hq₃
        internallyDisjoint₁₂ := h12_int
        internallyDisjoint₂₃ := h23_int
        internallyDisjoint₁₃ := h13_int
        disjoint_edges₁₂ := h12_e
        disjoint_edges₂₃ := h23_e
        disjoint_edges₁₃ := h13_e }
    have htheta := hG.theta_two_shortest_eq T_theta
    have hq₂_len : (P (cOrd a)).length + 1 ≤ q₂.length := by
      have hlen : γab.length = pathPos γ.1 xb - pathPos γ.1 xa :=
        pathSubpath_length γ.2 hxaγ hxbγ (le_of_lt hpos_ab)
      simp only [q₂, Graph.Walk.length_append]
      omega
    have hq₃_len : (P (cOrd c)).length + 1 ≤ q₃.length := by
      have hlen : γbc.length = pathPos γ.1 xc - pathPos γ.1 xb :=
        pathSubpath_length γ.2 hxbγ hxcγ (le_of_lt hpos_bc)
      simp only [q₃, Graph.Walk.length_append, Graph.Walk.length_reverse]
      omega
    have hmin_le : min q₂.length q₃.length ≤ q₁.length := by
      dsimp only [T_theta] at htheta
      omega
    have hmin_ge : min (P (cOrd a)).length (P (cOrd c)).length + 1 ≤ min q₂.length q₃.length := by
      omega
    exact le_trans hmin_ge hmin_le
  have hV_card := card_le_of_bounded_depth_parent V_fin w (Finset.mem_insert_self w _)
    (oneHopDep γ D w) (oneHopPar γ D w) D (2 * D)
    (oneHopDep_self γ D w) hV_dep_le hV_par hchild
  exact le_trans hT_le_V hV_card

/-- Degree-free 1-hop BFS cardinality bound: in a loopless graph with controlled cycles, at most
`oneHopBound D = 2 * (2 * D + 1) ^ D + 3` vertices of `γ` are 1-hop reachable from `w` within
distance `D`. -/
theorem card_gamma_verts_oneHop_le [DecidableEq V] [DecidableEq E]
    {G : Graph V E} [G.Loopless] (hG : HasControlledCycles G) {v₀ v : V}
    (γ : EndpointSimplePath G v₀ v) (D : ℕ) (w : V)
    [DecidablePred (OneHopReachable γ D w)] :
    (γ.1.support.toFinset.filter (OneHopReachable γ D w)).card ≤ oneHopBound D := by
  classical
  set S := γ.1.support.toFinset.filter (OneHopReachable γ D w)
  by_cases hw : w ∈ γ.1.support
  · set S_gt := S.filter fun x ↦ pathPos γ.1 w < pathPos γ.1 x
    set S_lt := S.filter fun x ↦ pathPos γ.1 x < pathPos γ.1 w
    have hcov : S ⊆ insert w (S_gt ∪ S_lt) := by
      intro x hx
      have hxγ : x ∈ γ.1.support := List.mem_toFinset.mp (Finset.mem_filter.mp hx).1
      rcases lt_trichotomy (pathPos γ.1 x) (pathPos γ.1 w) with hlt | heq | hgt
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hlt⟩))
      · exact Finset.mem_insert.mpr (Or.inl (eq_of_pathPos_eq hxγ hw heq))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hgt⟩))
    have hgt_le : S_gt.card ≤ (2 * D + 1) ^ D := by
      refine card_oneHop_side_le hG γ D w S_gt
        (fun x hx ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2)
        (fun hw' ↦ lt_irrefl _ (Finset.mem_filter.mp hw').2) ?_
      intro a ha b _ haγ hbγ hab hwsub
      have h1 := (Finset.mem_filter.mp ha).2
      have h2 := ((mem_support_pathSubpath_iff γ.2 haγ hbγ (le_of_lt hab)).mp hwsub).2.1
      omega
    have hlt_le : S_lt.card ≤ (2 * D + 1) ^ D := by
      refine card_oneHop_side_le hG γ D w S_lt
        (fun x hx ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2)
        (fun hw' ↦ lt_irrefl _ (Finset.mem_filter.mp hw').2) ?_
      intro a _ b hb haγ hbγ hab hwsub
      have h1 := (Finset.mem_filter.mp hb).2
      have h2 := ((mem_support_pathSubpath_iff γ.2 haγ hbγ (le_of_lt hab)).mp hwsub).2.2
      omega
    calc
      S.card ≤ (insert w (S_gt ∪ S_lt)).card := Finset.card_le_card hcov
      _ ≤ (S_gt ∪ S_lt).card + 1 := Finset.card_insert_le _ _
      _ ≤ S_gt.card + S_lt.card + 1 := by
        have := Finset.card_union_le S_gt S_lt
        omega
      _ ≤ oneHopBound D := by
        unfold oneHopBound
        omega
  · have hS_le : S.card ≤ (2 * D + 1) ^ D := by
      refine card_oneHop_side_le hG γ D w S
        (fun x hx ↦ (Finset.mem_filter.mp hx).2)
        (fun hw' ↦ hw (List.mem_toFinset.mp (Finset.mem_filter.mp hw').1)) ?_
      intro a _ b _ haγ hbγ hab hwsub
      exact hw ((mem_support_pathSubpath_iff γ.2 haγ hbγ (le_of_lt hab)).mp hwsub).1
    unfold oneHopBound
    omega

/-- Graph-distance predicate: `x` is reachable from `w` by a simple path of length `≤ D`. -/
def GraphDistLe (G : Graph V E) (D : ℕ) (w x : V) : Prop :=
  ∃ p : G.Walk w x, p.IsPath ∧ p.length ≤ D

theorem graphDistLe_def (G : Graph V E) (D : ℕ) (w x : V) :
    GraphDistLe G D w x = (∃ p : G.Walk w x, p.IsPath ∧ p.length ≤ D) := by rfl

@[simp]
theorem graphDistLe_iff {G : Graph V E} {D : ℕ} {w x : V} :
    GraphDistLe G D w x ↔ ∃ p : G.Walk w x, p.IsPath ∧ p.length ≤ D := by rfl

/-- Explicit computable upper bound on `{x ∈ γ.1.support | GraphDistLe G D w x}`. -/
def bfsBound (D : ℕ) : ℕ :=
  (oneHopBound D + 1) ^ (D + 1)

private def HitAtMost [DecidableEq V] {G : Graph V E} {v₀ v : V} (γ : EndpointSimplePath G v₀ v)
    (D m : ℕ) (w x : V) : Prop :=
  x ∈ γ.1.support ∧
    ∃ p : G.Walk w x, p.IsPath ∧ p.length ≤ D ∧
      (p.support.filter (fun z ↦ decide (z ∈ γ.1.support))).length ≤ m

private lemma card_hitAtMost_le [DecidableEq V] [DecidableEq E]
    {G : Graph V E} [G.Loopless] (hG : HasControlledCycles G) {v₀ v : V}
    (γ : EndpointSimplePath G v₀ v) (D : ℕ) (w : V) :
    ∀ (m : ℕ) [DecidablePred (HitAtMost γ D m w)],
    (γ.1.support.toFinset.filter (HitAtMost γ D m w)).card + 1 ≤ (oneHopBound D + 1) ^ m := by
  intro m
  induction m with
  | zero =>
    intro _
    have hempty : (γ.1.support.toFinset.filter (HitAtMost γ D 0 w)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hxγ, p, _, _, hlen⟩ := (Finset.mem_filter.mp hx).2
      have hmem : x ∈ p.support.filter (fun z ↦ decide (z ∈ γ.1.support)) :=
        List.mem_filter.mpr ⟨p.end_mem_support, decide_eq_true hxγ⟩
      have hpos : 0 < (p.support.filter (fun z ↦ decide (z ∈ γ.1.support))).length :=
        List.length_pos_of_mem hmem
      omega
    simp [hempty]
  | succ m ih =>
    intro hdec
    classical
    have hcard_eq : (@Finset.filter _ (HitAtMost γ D (m + 1) w) hdec γ.1.support.toFinset).card =
        (γ.1.support.toFinset.filter (HitAtMost γ D (m + 1) w)).card := by
      congr 1
    rw [hcard_eq]
    set Sm := γ.1.support.toFinset.filter (HitAtMost γ D m w)
    set Sm1 := γ.1.support.toFinset.filter (HitAtMost γ D (m + 1) w)
    set Hw := γ.1.support.toFinset.filter (OneHopReachable γ D w)
    have hcov : Sm1 ⊆ Hw ∪ Sm.biUnion (fun z ↦ γ.1.support.toFinset.filter
        (OneHopReachable γ D z)) := by
      intro x hx
      obtain ⟨hxγ_fs, hxγ, p, hp, hplen, hhit⟩ := Finset.mem_filter.mp hx
      by_cases h1hop : ∀ z ∈ p.support, z ∈ γ.1.support → z = w ∨ z = x
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxγ_fs, hxγ, p, hp, hplen, h1hop⟩)
      · push Not at h1hop
        obtain ⟨z₀, hz₀p, hz₀γ, hz₀w, hz₀x⟩ := h1hop
        set A := p.support.toFinset.filter fun z ↦ z ∈ γ.1.support ∧ z ≠ x
        have hAne : A.Nonempty :=
          ⟨z₀, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hz₀p, hz₀γ, hz₀x⟩⟩
        obtain ⟨z, hzA, hzmax⟩ := Finset.exists_max_image A (pathPos p) hAne
        obtain ⟨hzp_fs, hzγ, hzx⟩ := Finset.mem_filter.mp hzA
        have hzp : z ∈ p.support := List.mem_toFinset.mp hzp_fs
        let p₁ : G.Walk w z := p.takeUntil z hzp
        let p₂ : G.Walk z x := p.dropUntil z hzp
        have hp₁_hit : (p₁.support.filter (fun y ↦ decide (y ∈ γ.1.support))).length ≤ m := by
          have hsup : p.support = p₁.support ++ p₂.support.tail := by
            conv_lhs => rw [← p.takeUntil_append_dropUntil hzp]
            exact Graph.Walk.support_append _ _
          have hx_tail : x ∈ p₂.support.tail :=
            (p₂.mem_support_iff.mp p₂.end_mem_support).resolve_left (Ne.symm hzx)
          have hx_f : x ∈ p₂.support.tail.filter (fun y ↦ decide (y ∈ γ.1.support)) :=
            List.mem_filter.mpr ⟨hx_tail, decide_eq_true hxγ⟩
          have hpos : 0 < (p₂.support.tail.filter (fun y ↦ decide (y ∈ γ.1.support))).length :=
            List.length_pos_of_mem hx_f
          rw [hsup, List.filter_append, List.length_append] at hhit
          omega
        have hz_Sm : z ∈ Sm :=
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hzγ, hzγ, p₁, hp.takeUntil hzp,
            le_trans (p.length_takeUntil_le_length hzp) hplen, hp₁_hit⟩
        have hx_1hop : OneHopReachable γ D z x := by
          refine ⟨hxγ, p₂, hp.dropUntil hzp,
            le_trans (p.length_dropUntil_le_length hzp) hplen, fun y hyp₂ hyγ ↦ ?_⟩
          by_cases hyx : y = x
          · exact Or.inr hyx
          · obtain ⟨hyp, hge⟩ := (mem_support_dropUntil_iff hp hzp).mp hyp₂
            have hyA : y ∈ A := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hyp, hyγ, hyx⟩
            have hle := hzmax y hyA
            exact Or.inl (eq_of_pathPos_eq hyp hzp (le_antisymm hle hge))
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨z, hz_Sm, Finset.mem_filter.mpr ⟨hxγ_fs, hx_1hop⟩⟩)
    have hHw : Hw.card ≤ oneHopBound D := card_gamma_verts_oneHop_le hG γ D w
    have hbi : (Sm.biUnion fun z ↦ γ.1.support.toFinset.filter (OneHopReachable γ D z)).card ≤
        Sm.card * oneHopBound D := by
      calc
        (Sm.biUnion fun z ↦ γ.1.support.toFinset.filter (OneHopReachable γ D z)).card
          ≤ ∑ z ∈ Sm, (γ.1.support.toFinset.filter (OneHopReachable γ D z)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ Sm, oneHopBound D :=
            Finset.sum_le_sum fun z _ ↦ card_gamma_verts_oneHop_le hG γ D z
        _ = Sm.card * oneHopBound D := by simp
    have hSm1 : Sm1.card ≤ (Sm.card + 1) * oneHopBound D := by
      have h1 := Finset.card_le_card hcov
      have h2 := Finset.card_union_le Hw
        (Sm.biUnion fun z ↦ γ.1.support.toFinset.filter (OneHopReachable γ D z))
      linarith
    have hpow : (Sm.card + 1) * oneHopBound D + 1 ≤ (oneHopBound D + 1) ^ (m + 1) := by
      have hpos : 1 ≤ (oneHopBound D + 1) ^ m := Nat.one_le_pow m _ (Nat.succ_pos _)
      have hmul : (Sm.card + 1) * oneHopBound D ≤ (oneHopBound D + 1) ^ m * oneHopBound D :=
        Nat.mul_le_mul_right (oneHopBound D) ih
      rw [pow_succ]
      nlinarith
    omega

/-- Degree-free multi-hop BFS cardinality bound: in a loopless graph with controlled cycles, at
most `bfsBound D` vertices of `γ` lie within graph distance `D` of any vertex `w`. -/
theorem card_gamma_verts_dist_le [DecidableEq V] [DecidableEq E]
    {G : Graph V E} [G.Loopless] (hG : HasControlledCycles G) {v₀ v : V}
    (γ : EndpointSimplePath G v₀ v) (D : ℕ) (w : V)
    [DecidablePred (GraphDistLe G D w)] :
    (γ.1.support.toFinset.filter (GraphDistLe G D w)).card ≤ bfsBound D := by
  classical
  have hsub : γ.1.support.toFinset.filter (GraphDistLe G D w) ⊆
      γ.1.support.toFinset.filter (HitAtMost γ D (D + 1) w) := by
    intro x hx
    obtain ⟨hxγ_fs, p, hp, hlen⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hxγ_fs, List.mem_toFinset.mp hxγ_fs, p, hp, hlen, ?_⟩
    have h1 : (p.support.filter (fun z ↦ decide (z ∈ γ.1.support))).length ≤ p.support.length :=
      List.length_filter_le _ _
    rw [p.length_support] at h1
    omega
  have hcard := card_hitAtMost_le hG γ D w (D + 1)
  have hle := Finset.card_le_card hsub
  unfold bfsBound
  omega

end BFSUnimodality

end Papers.arxiv_2511_15855
