module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge M. Martínez-Montejano, Héctor Méndez,
   Yajaida N. Velázquez-Inzunza, "The hyperspace {\omega}(f) when f is a transitive dendrite
   mapping", arXiv:2502.02778, https://arxiv.org/abs/2502.02778v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02778.ExampleCone

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Unique Finite and Infinite Itineraries for $D_\infty$

This module constructs the inductive itinerary type `DendriteItin` covering the origin $\mathbf{0}$,
the finite itineraries $(n_1, a_{m_1}, \dots, n_k, r)$ on $\bigcup_{n=1}^\infty D_n$, and the
infinite itineraries $(n_1, a_{m_1}, \dots)$ on $D_\infty \setminus \bigcup_{n=1}^\infty D_n$ from
Section~4 of `arXiv:2502.02778` (`main.tex:469-516`), and builds
the bijection `itinEquiv : DendriteItin ≃ DInfty`.

## Source correspondence

- Source file: `main.tex` (`arXiv:2502.02778v1`)
- Finite and infinite itineraries (`main.tex:469-516`):
  `Papers.arxiv_2502_02778.prefixOf`, `Papers.arxiv_2502_02778.evalInf`,
  `Papers.arxiv_2502_02778.DendriteItin`, `Papers.arxiv_2502_02778.evalItin`,
  `Papers.arxiv_2502_02778.itinEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02778

open Set Function Filter Topology TopologicalSpace

section UniqueItineraries

/-- Prefix of length `k` of an infinite coordinate sequence `σ : ℕ → ℕ × ℕ`. -/
def prefixOf (σ : ℕ → ℕ × ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | k + 1 => prefixOf σ k ++ [σ k]

@[simp]
lemma prefixOf_zero (σ : ℕ → ℕ × ℕ) : prefixOf σ 0 = [] := by
  unfold prefixOf; rfl

@[simp]
lemma prefixOf_succ (σ : ℕ → ℕ × ℕ) (k : ℕ) :
    prefixOf σ (k + 1) = prefixOf σ k ++ [σ k] := by
  simp [prefixOf]

@[simp]
lemma prefixOf_length (σ : ℕ → ℕ × ℕ) (k : ℕ) : (prefixOf σ k).length = k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

lemma prefixOf_ne_nil {σ : ℕ → ℕ × ℕ} {k : ℕ} (hk : 1 ≤ k) : prefixOf σ k ≠ [] := by
  intro h
  have := congrArg List.length h
  simp at this
  omega

lemma prefixOf_isPrefix {σ : ℕ → ℕ × ℕ} {k m : ℕ} (hkm : k ≤ m) :
    prefixOf σ k <+: prefixOf σ m := by
  induction hkm with
  | refl => exact List.prefix_rfl
  | @step m _ ih => exact ih.trans ⟨[σ m], (prefixOf_succ σ m).symm⟩

lemma eq_prefixOf_of_isPrefix {σ : ℕ → ℕ × ℕ} {p : List (ℕ × ℕ)} {k : ℕ}
    (hpk : p <+: prefixOf σ k) : p = prefixOf σ p.length := by
  have hlen : p.length ≤ k := (hpk.length_le).trans_eq (prefixOf_length σ k)
  obtain ⟨suf₁, hsuf₁⟩ := hpk
  obtain ⟨suf₂, hsuf₂⟩ := prefixOf_isPrefix (σ := σ) hlen
  have ht1 : (prefixOf σ k).take p.length = p := by
    rw [← hsuf₁, List.take_left]
  have ht2 : (prefixOf σ k).take p.length = prefixOf σ p.length := by
    rw [← hsuf₂]
    exact List.take_left' (prefixOf_length σ p.length)
  exact ht1.symm.trans ht2

lemma starCone_prefixOf_diam_le (σ : ℕ → ℕ × ℕ) (k : ℕ) :
    Metric.diam (starCone (prefixOf σ (k + 1))) ≤ (1 / 2 : ℝ) ^ (5 * k) := by
  have hd := starCone_diam_le (prefixOf σ (k + 1)) (prefixOf_ne_nil (by omega))
  rw [prefixOf_length] at hd
  have hpow : (1 / 2 : ℝ) ^ (5 * (k + 1) + coordSum (prefixOf σ (k + 1)) - 5) ≤
      (1 / 2 : ℝ) ^ (5 * k) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact hd.trans hpow

lemma existsUnique_mem_iInter_starCone_prefixOf (σ : ℕ → ℕ × ℕ) :
    ∃! z : Plane, ∀ k : ℕ, z ∈ starCone (prefixOf σ k) := by
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k ↦ starCone (prefixOf σ k))
    (fun k ↦ by rw [prefixOf_succ]; exact starCone_append_subset _ _)
    (fun k ↦ ⟨starCenter (prefixOf σ k), starCenter_mem_starCone _⟩)
    (starCone_isCompact _) (fun k ↦ starCone_isClosed _)
  rw [mem_iInter] at hz
  refine ⟨z, hz, fun w hw ↦ ?_⟩
  rw [← dist_eq_zero]
  refine le_antisymm ?_ dist_nonneg
  have h5k : Tendsto (fun k : ℕ ↦ 5 * k) atTop atTop := by
    rw [tendsto_atTop_atTop]
    exact fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have htend0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (5 * k)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp h5k
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend0 fun k ↦ ?_
  have hle : dist w z ≤ Metric.diam (starCone (prefixOf σ (k + 1))) :=
    Metric.dist_le_diam_of_mem (starCone_isCompact _).isBounded (hw (k + 1)) (hz (k + 1))
  exact hle.trans (starCone_prefixOf_diam_le σ k)

/-- Planar point evaluated from an infinite itinerary `σ : ℕ → ℕ × ℕ`. -/
noncomputable def evalInf (σ : ℕ → ℕ × ℕ) : Plane :=
  (existsUnique_mem_iInter_starCone_prefixOf σ).choose

lemma evalInf_mem_starCone (σ : ℕ → ℕ × ℕ) (k : ℕ) :
    evalInf σ ∈ starCone (prefixOf σ k) :=
  (existsUnique_mem_iInter_starCone_prefixOf σ).choose_spec.1 k

lemma eq_evalInf_of_forall_mem {σ : ℕ → ℕ × ℕ} {z : Plane}
    (hz : ∀ k : ℕ, z ∈ starCone (prefixOf σ k)) : z = evalInf σ :=
  (existsUnique_mem_iInter_starCone_prefixOf σ).choose_spec.2 z hz

lemma tendsto_starCenter_prefixOf (σ : ℕ → ℕ × ℕ) :
    Tendsto (fun k ↦ starCenter (prefixOf σ k)) atTop (nhds (evalInf σ)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h5k : Tendsto (fun k : ℕ ↦ 5 * k) atTop atTop := by
    rw [tendsto_atTop_atTop]
    exact fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have htend0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (5 * k)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp h5k
  rw [← tendsto_add_atTop_iff_nat 1]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) htend0
  have hle : dist (starCenter (prefixOf σ (k + 1))) (evalInf σ) ≤
      Metric.diam (starCone (prefixOf σ (k + 1))) :=
    Metric.dist_le_diam_of_mem (starCone_isCompact _).isBounded
      (starCenter_mem_starCone _) (evalInf_mem_starCone σ (k + 1))
  exact hle.trans (starCone_prefixOf_diam_le σ k)

lemma evalInf_mem_DInftySet (σ : ℕ → ℕ × ℕ) : evalInf σ ∈ DInftySet :=
  isClosed_DInftySet.mem_of_tendsto (tendsto_starCenter_prefixOf σ)
    (Eventually.of_forall fun k ↦
      DUnionSet_subset_DInftySet (starCenter_mem_DUnionSet (prefixOf σ k)))

/-- Symbolic itinerary of a point in $D_\infty$: origin, finite itinerary
$(n_1, a_{m_1}, \dots, n_k, r)$ with $r \in (0, 1]$, or infinite itinerary
$(n_1, a_{m_1}, n_2, a_{m_2}, \dots)$. -/
inductive DendriteItin : Type
  | /-- Origin `(0)`. -/
    origin : DendriteItin
  | /-- Finite itinerary `(n_1, a_{m_1}, ..., n_k, r)` (`r ∈ (0, 1]`). -/
    fin : List (ℕ × ℕ) → ℕ → Set.Ioc (0 : ℝ) 1 → DendriteItin
  | /-- Infinite itinerary `(n_1, a_{m_1}, n_2, a_{m_2}, ...)`. -/
    inf : (ℕ → ℕ × ℕ) → DendriteItin

/-- Planar realization of an itinerary `x : DendriteItin`. -/
noncomputable def evalItin : DendriteItin → Plane
  | .origin => 0
  | .fin p n r => (beamAt p n).point r.1
  | .inf σ => evalInf σ

@[simp]
lemma evalItin_origin : evalItin .origin = 0 := by
  unfold evalItin; rfl

@[simp]
lemma evalItin_fin (p : List (ℕ × ℕ)) (n : ℕ) (r : Set.Ioc (0 : ℝ) 1) :
    evalItin (.fin p n r) = (beamAt p n).point r.1 := by
  unfold evalItin; rfl

@[simp]
lemma evalItin_inf (σ : ℕ → ℕ × ℕ) : evalItin (.inf σ) = evalInf σ := by
  unfold evalItin; rfl

lemma evalItin_mem_DInftySet (x : DendriteItin) : evalItin x ∈ DInftySet := by
  cases x with
  | origin => exact zero_mem_DInftySet
  | fin p n r =>
    exact DUnionSet_subset_DInftySet (beamAt_segment_subset_DUnionSet p n
      ((beamAt p n).point_mem_segment ⟨r.2.1.le, r.2.2⟩))
  | inf σ => exact evalInf_mem_DInftySet σ

private lemma fin_ne_starCenter (p : List (ℕ × ℕ)) (n : ℕ) (r : Set.Ioc (0 : ℝ) 1) :
    (beamAt p n).point r.1 ≠ starCenter p := by
  intro h
  rw [← beamAt_base_eq_starCenter p n, ← (beamAt p n).point_zero] at h
  exact r.2.1.ne' ((beamAt p n).point_injective h)

private lemma fin_ne_origin (p : List (ℕ × ℕ)) (n : ℕ) (r : Set.Ioc (0 : ℝ) 1) :
    (beamAt p n).point r.1 ≠ 0 := by
  cases p with
  | nil => simpa [starCenter_nil] using fin_ne_starCenter [] n r
  | cons hd tl =>
    intro h0
    have hmem : (0 : Plane) ∈ starCone ([] ++ hd :: tl) := by
      simpa [h0] using beamAt_segment_subset_starCone (hd :: tl) n
        ((beamAt (hd :: tl) n).point_mem_segment ⟨r.2.1.le, r.2.2⟩)
    exact starCenter_notMem_starCone_append [] hd tl (starCenter_nil ▸ hmem)

private lemma inf_ne_origin (σ : ℕ → ℕ × ℕ) : evalInf σ ≠ 0 := by
  intro h0
  have hmem : (0 : Plane) ∈ starCone ([] ++ [σ 0]) := by
    simpa [prefixOf, h0] using evalInf_mem_starCone σ 1
  exact starCenter_notMem_starCone_append [] (σ 0) [] (starCenter_nil ▸ hmem)

private lemma inf_ne_fin (σ : ℕ → ℕ × ℕ) (p : List (ℕ × ℕ)) (n : ℕ) (r : Set.Ioc (0 : ℝ) 1) :
    evalInf σ ≠ (beamAt p n).point r.1 := by
  intro heq
  let q := prefixOf σ (p.length + 2)
  have hzq : evalInf σ ∈ starCone q := evalInf_mem_starCone σ (p.length + 2)
  have hzp : evalInf σ ∈ (beamAt p n).segment :=
    heq ▸ (beamAt p n).point_mem_segment ⟨r.2.1.le, r.2.2⟩
  have hqp : ¬ q <+: p := fun h ↦ by
    have := h.length_le
    simp [q] at this
  by_cases hpq : p <+: q
  · have hp_eq : p = prefixOf σ p.length := eq_prefixOf_of_isPrefix hpq
    have hq_eq : q = p ++ (σ p.length) :: [σ (p.length + 1)] := by
      rw [hp_eq]
      simp [q, prefixOf_succ, List.append_assoc]
    rw [hq_eq] at hzq
    exact disjoint_left.mp (starCone_disjoint_beamAt_segment_of p n (Or.inr (List.cons_ne_nil _ _)))
      hzq hzp
  · exact disjoint_left.mp (starCone_disjoint_of_incomparable hpq hqp)
      (beamAt_segment_subset_starCone p n hzp) hzq

private lemma evalInf_injective : Function.Injective evalInf := by
  intro σ₁ σ₂ h
  by_contra hne
  have hex : ∃ k : ℕ, σ₁ k ≠ σ₂ k := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  classical
  let k := Nat.find hex
  have hk_ne : σ₁ k ≠ σ₂ k := Nat.find_spec hex
  have hpref_eq : prefixOf σ₁ k = prefixOf σ₂ k := by
    suffices hrec : ∀ j ≤ k, prefixOf σ₁ j = prefixOf σ₂ j from hrec k le_rfl
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj_lt : j < k := hj
      have hjk : σ₁ j = σ₂ j := by
        by_contra hneq
        exact Nat.find_min hex hj_lt hneq
      simp [prefixOf_succ, ih (Nat.le_of_lt hj_lt), hjk]
  have h12 : ¬ prefixOf σ₁ (k + 1) <+: prefixOf σ₂ (k + 1) := by
    intro ⟨t, ht⟩
    have ht0 : t = [] := List.length_eq_zero_iff.mp (by
      have := congrArg List.length ht
      simp only [List.length_append, prefixOf_length] at this
      omega)
    rw [ht0, List.append_nil, prefixOf_succ, prefixOf_succ, hpref_eq] at ht
    exact hk_ne (by simpa using List.append_cancel_left ht)
  have h21 : ¬ prefixOf σ₂ (k + 1) <+: prefixOf σ₁ (k + 1) := by
    intro ⟨t, ht⟩
    have ht0 : t = [] := List.length_eq_zero_iff.mp (by
      have := congrArg List.length ht
      simp only [List.length_append, prefixOf_length] at this
      omega)
    rw [ht0, List.append_nil, prefixOf_succ, prefixOf_succ, hpref_eq] at ht
    exact hk_ne.symm (by simpa using List.append_cancel_left ht)
  exact disjoint_left.mp (starCone_disjoint_of_incomparable h12 h21)
    (evalInf_mem_starCone σ₁ (k + 1)) (h ▸ evalInf_mem_starCone σ₂ (k + 1))

private lemma fin_inj_ordered {p₁ p₂ : List (ℕ × ℕ)} {n₁ n₂ : ℕ}
    {r₁ r₂ : Set.Ioc (0 : ℝ) 1} (hlen : p₁.length ≤ p₂.length)
    (heq : (beamAt p₁ n₁).point r₁.1 = (beamAt p₂ n₂).point r₂.1) :
    p₁ = p₂ ∧ n₁ = n₂ ∧ r₁ = r₂ := by
  by_cases hp : p₁ = p₂
  · subst hp
    by_cases hn : n₁ = n₂
    · subst hn
      exact ⟨rfl, rfl, Subtype.ext ((beamAt p₁ n₁).point_injective heq)⟩
    · have hinter := beamAt_segment_inter p₁ hn
      have hz1 : (beamAt p₁ n₁).point r₁.1 ∈ (beamAt p₁ n₁).segment :=
        (beamAt p₁ n₁).point_mem_segment ⟨r₁.2.1.le, r₁.2.2⟩
      have hz2 : (beamAt p₁ n₁).point r₁.1 ∈ (beamAt p₁ n₂).segment :=
        heq ▸ (beamAt p₁ n₂).point_mem_segment ⟨r₂.2.1.le, r₂.2.2⟩
      exact absurd (mem_singleton_iff.mp (hinter ▸ ⟨hz1, hz2⟩)) (fin_ne_starCenter p₁ n₁ r₁)
  · have hqp : ¬ p₂ <+: p₁ := fun ⟨t, ht⟩ ↦ hp <| by
      have ht0 : t = [] := List.length_eq_zero_iff.mp (by
        have := congrArg List.length ht
        simp only [List.length_append] at this
        omega)
      rw [ht0, List.append_nil] at ht
      exact ht.symm
    by_cases hpq : p₁ <+: p₂
    · obtain ⟨q, rfl⟩ := hpq
      cases q with
      | nil => exact absurd (List.append_nil p₁).symm hp
      | cons hd tl =>
        have hz1 : (beamAt p₁ n₁).point r₁.1 ∈ (beamAt p₁ n₁).segment :=
          (beamAt p₁ n₁).point_mem_segment ⟨r₁.2.1.le, r₁.2.2⟩
        have hz2 : (beamAt p₁ n₁).point r₁.1 ∈ starCone (p₁ ++ hd :: tl) :=
          heq ▸ beamAt_segment_subset_starCone (p₁ ++ hd :: tl) n₂
            ((beamAt (p₁ ++ hd :: tl) n₂).point_mem_segment ⟨r₂.2.1.le, r₂.2.2⟩)
        by_cases hcond : hd.1 = n₁ ∧ tl = []
        · rcases hcond with ⟨h1, rfl⟩
          have hinter := starCone_inter_beamAt_segment_eq_singleton p₁ hd.1 hd.2
          have hz_seg : (beamAt (p₁ ++ [hd]) n₂).point r₂.1 ∈ (beamAt p₁ hd.1).segment := by
            rw [h1, ← heq]; exact hz1
          have hz_sc :
              (beamAt (p₁ ++ [hd]) n₂).point r₂.1 ∈ starCone (p₁ ++ [(hd.1, hd.2)]) := by
            rw [← Prod.eta hd, ← heq]; exact hz2
          have hz_ctr : (beamAt (p₁ ++ [hd]) n₂).point r₂.1 = starCenter (p₁ ++ [hd]) := by
            have hmem : (beamAt (p₁ ++ [hd]) n₂).point r₂.1 ∈
                starCone (p₁ ++ [(hd.1, hd.2)]) ∩ (beamAt p₁ hd.1).segment := ⟨hz_sc, hz_seg⟩
            rw [hinter, mem_singleton_iff] at hmem
            rwa [← Prod.eta hd] at hmem
          exact absurd hz_ctr (fin_ne_starCenter (p₁ ++ [hd]) n₂ r₂)
        · have hcond' : hd.1 ≠ n₁ ∨ tl ≠ [] := by
            by_cases h1 : hd.1 = n₁
            · exact Or.inr fun htl ↦ hcond ⟨h1, htl⟩
            · exact Or.inl h1
          exact absurd hz1 (disjoint_left.mp (starCone_disjoint_beamAt_segment_of p₁ n₁ hcond') hz2)
    · exact absurd heq (fun h ↦ disjoint_left.mp (starCone_disjoint_of_incomparable hpq hqp)
        (beamAt_segment_subset_starCone p₁ n₁
          ((beamAt p₁ n₁).point_mem_segment ⟨r₁.2.1.le, r₁.2.2⟩))
        (h ▸ beamAt_segment_subset_starCone p₂ n₂
          ((beamAt p₂ n₂).point_mem_segment ⟨r₂.2.1.le, r₂.2.2⟩)))

lemma evalItin_injective : Function.Injective evalItin := by
  rintro (⟨⟩ | ⟨p₁, n₁, r₁⟩ | ⟨σ₁⟩) (⟨⟩ | ⟨p₂, n₂, r₂⟩ | ⟨σ₂⟩) h
  · rfl
  · exact absurd h.symm (fin_ne_origin p₂ n₂ r₂)
  · exact absurd h.symm (inf_ne_origin σ₂)
  · exact absurd h (fin_ne_origin p₁ n₁ r₁)
  · rcases le_total p₁.length p₂.length with hle | hle
    · obtain ⟨rfl, rfl, rfl⟩ := fin_inj_ordered hle h
      rfl
    · obtain ⟨h1, h2, h3⟩ := fin_inj_ordered hle h.symm
      rw [h1, h2, h3]
  · exact absurd h.symm (inf_ne_fin σ₂ p₁ n₁ r₁)
  · exact absurd h (inf_ne_origin σ₁)
  · exact absurd h (inf_ne_fin σ₁ p₂ n₂ r₂)
  · exact congrArg DendriteItin.inf (evalInf_injective h)

private lemma exists_itin_of_mem_DUnionSet {z : Plane} (hz : z ∈ DUnionSet) :
    ∃ x : DendriteItin, evalItin x = z := by
  obtain ⟨p, n, hseg⟩ := mem_DUnionSet_iff.mp hz
  obtain ⟨t, ht, htz⟩ := (beamAt p n).mem_segment_iff_exists.mp hseg
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [(beamAt p n).point_zero, beamAt_base_eq_starCenter p n] at htz
    subst htz
    induction p using List.reverseRecOn with
    | nil => exact ⟨.origin, by simp [starCenter_nil]⟩
    | append_singleton q a _ =>
      rcases a with ⟨n₀, i₀⟩
      refine ⟨.fin q n₀ ⟨dyadicSeq i₀, dyadicSeq_pos i₀, (dyadicSeq_lt_one i₀).le⟩, ?_⟩
      rw [evalItin_fin, ← Beam.childCenter_def, ← starCenter_append_singleton]
  · exact ⟨.fin p n ⟨t, ht0, ht.2⟩, htz⟩

lemma evalItin_surjective : ∀ z ∈ DInftySet, ∃ x : DendriteItin, evalItin x = z := by
  intro z hzD
  by_cases hzU : z ∈ DUnionSet
  · exact exists_itin_of_mem_DUnionSet hzU
  · have hz_not : ∀ p : List (ℕ × ℕ), z ∉ starSet p := fun p hzp ↦
      hzU (starSet_subset_DUnionSet p hzp)
    classical
    let extPair : List (ℕ × ℕ) → ℕ × ℕ := fun p ↦
      if h : z ∈ DInftySet ∩ starCone p then
        let ex := mem_DInftySet_inter_starCone_branch h (hz_not p)
        (ex.choose, ex.choose_spec.choose)
      else (0, 0)
    let pref : ℕ → List (ℕ × ℕ) :=
      Nat.rec [] (fun _ p ↦ p ++ [extPair p])
    let σ : ℕ → ℕ × ℕ := fun k ↦ extPair (pref k)
    have hpref_eq : ∀ k, pref k = prefixOf σ k := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        change pref k ++ [extPair (pref k)] = prefixOf σ k ++ [σ k]
        dsimp only [σ]
        rw [ih]
    have hz_all : ∀ k : ℕ, z ∈ DInftySet ∩ starCone (prefixOf σ k) := fun k ↦ by
      induction k with
      | zero =>
        rw [prefixOf_zero, starCone_nil]
        exact ⟨hzD, DInftySet_subset_closedBall hzD⟩
      | succ k _ =>
        rw [prefixOf_succ, ← hpref_eq k]
        change z ∈ DInftySet ∩ starCone (pref k ++ [extPair (pref k)])
        have h1 : z ∈ DInftySet ∩ starCone (pref k) := by rwa [hpref_eq k]
        have hstep : extPair (pref k) =
            let ex := mem_DInftySet_inter_starCone_branch h1 (hz_not (pref k))
            (ex.choose, ex.choose_spec.choose) := dite_eq_left h1
        rw [hstep]
        exact (mem_DInftySet_inter_starCone_branch h1 (hz_not (pref k))).choose_spec.choose_spec
    exact ⟨.inf σ, (eq_evalInf_of_forall_mem fun k ↦ (hz_all k).2).symm⟩

/-- Planar realization map `DendriteItin → DInfty`. -/
noncomputable def itinToDInfty (x : DendriteItin) : DInfty :=
  ⟨evalItin x, evalItin_mem_DInftySet x⟩

lemma itinToDInfty_bijective : Function.Bijective itinToDInfty := by
  refine ⟨fun a b hab ↦ evalItin_injective (congrArg Subtype.val hab), fun ⟨z, hz⟩ ↦ ?_⟩
  obtain ⟨x, hx⟩ := evalItin_surjective z hz
  exact ⟨x, Subtype.ext hx⟩

/-- Canonical bijection between symbolic itineraries `DendriteItin` and `DInfty`. -/
noncomputable def itinEquiv : DendriteItin ≃ DInfty :=
  Equiv.ofBijective itinToDInfty itinToDInfty_bijective

@[simp]
lemma coe_itinEquiv (x : DendriteItin) : (itinEquiv x : Plane) = evalItin x := by
  rfl

lemma itinEquiv_origin : (itinEquiv .origin : Plane) = 0 := by
  simp

end UniqueItineraries

end Papers.arxiv_2502_02778
