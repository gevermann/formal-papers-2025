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

public import PaperLib.Dynamics.Topological.OmegaLimit
public import Papers.arxiv_2502_02778.ExampleMap

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Shift Continuity, Steps 1–3, and Remark 4.2(ii)–(v) for $f : D_\infty \to D_\infty$

This module establishes:

1. Continuity of the right-inverse shift map `shiftOne : DInfty → DInfty` (`continuous_shiftOne`)
   via uniform approximation by `shiftOne ∘ retract (k + 1) (2 ^ k)`.
2. Steps 1–3 of Section~4 of `arXiv:2502.02778` (`main.tex:414-465`):
   behavior of `fMap` on `B_0`, linear homeomorphisms `B_{n+1} ≃ₜ B_n`, strong invariance of each
   finite stage `D_{d+1}`, Step 2(i)–(ii) homeomorphisms, Step 3(i)–(ii) coordinate identities, and
   `discreteOmegaLimit fMap x = {originPt}` for all $x \in \bigcup_{n=1}^\infty D_n$ (hence on
   $D_1, D_2, D_3$).
3. Remark~4.2(ii)–(v) (`main.tex:481-489`): `branchE (n + 1) ≃ₜ branchE n`,
   `(⋃ n ≥ k, branchE n) ≃ₜ DInfty`, `fMap '' branchE 0 = ⋃ n ≥ 1, branchE n`, and
   `subDendriteEa i ≃ₜ DInfty`.

## Main declarations

- `Papers.arxiv_2502_02778.dist_shiftOne_retract_le`,
  `Papers.arxiv_2502_02778.continuous_shiftOne`: continuity of `shiftOne`.
- `Papers.arxiv_2502_02778.fMap_image_B0`, `Papers.arxiv_2502_02778.rootBeam_succ_homeomorph`,
  `Papers.arxiv_2502_02778.fMap_image_DLevel`,
  `Papers.arxiv_2502_02778.DLevel2_branch_succ_homeomorph`,
  `Papers.arxiv_2502_02778.starSet_singleton_zero_homeomorph`: Steps 1–2 structural maps.
- `Papers.arxiv_2502_02778.exists_iterate_fMap_eq_origin_of_mem_DUnionSet`,
  `Papers.arxiv_2502_02778.discreteOmegaLimit_fMap_eq_origin_of_mem_DUnionSet`,
  `Papers.arxiv_2502_02778.discreteOmegaLimit_fMap_eq_origin_of_mem_DLevel`:
  all points of finite stages converge to `{originPt}` under `fMap`.
- `Papers.arxiv_2502_02778.branchE_succ_homeomorph`,
  `Papers.arxiv_2502_02778.iUnion_branchE_ge_homeomorph`,
  `Papers.arxiv_2502_02778.fMap_image_branchE_zero`,
  `Papers.arxiv_2502_02778.subDendriteEa_homeomorph`: Remark~4.2(ii)–(v).

## Source correspondence

- Source file: `main.tex` (`arXiv:2502.02778v1`)
- Steps 1–3 (`main.tex:414-465`): `Papers.arxiv_2502_02778.fMap_image_B0`,
  `Papers.arxiv_2502_02778.rootBeam_succ_homeomorph`,
  `Papers.arxiv_2502_02778.fMap_image_DLevel`,
  `Papers.arxiv_2502_02778.DLevel2_branch_succ_homeomorph`,
  `Papers.arxiv_2502_02778.starSet_singleton_zero_homeomorph`,
  `Papers.arxiv_2502_02778.fMap_step3_succ`, `Papers.arxiv_2502_02778.fMap_step3_zero`,
  `Papers.arxiv_2502_02778.discreteOmegaLimit_fMap_eq_origin_of_mem_DLevel`.
- Remark 4.2(ii)–(v) (`main.tex:481-489`):
  `Papers.arxiv_2502_02778.branchE_succ_homeomorph`,
  `Papers.arxiv_2502_02778.iUnion_branchE_ge_homeomorph`,
  `Papers.arxiv_2502_02778.fMap_image_branchE_zero`,
  `Papers.arxiv_2502_02778.subDendriteEa_homeomorph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02778

open Set Function Filter Topology TopologicalSpace Dynamics

section ContinuityOfShiftOne

private def shiftPrefix : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (n₀, i₀) :: rest => (n₀ + 1, i₀) :: rest

private lemma shiftPrefix_ne_nil {p : List (ℕ × ℕ)} (hp : p ≠ []) : shiftPrefix p ≠ [] := by
  cases p with
  | nil => exact absurd rfl hp
  | cons a rest => simp [shiftPrefix]

private lemma shiftPrefix_append {p : List (ℕ × ℕ)} (hp : p ≠ []) (s : List (ℕ × ℕ)) :
    shiftPrefix (p ++ s) = shiftPrefix p ++ s := by
  cases p with
  | nil => exact absurd rfl hp
  | cons a rest => simp [shiftPrefix]

private lemma shiftPrefix_length (p : List (ℕ × ℕ)) : (shiftPrefix p).length = p.length := by
  cases p with
  | nil => rfl
  | cons a rest => simp [shiftPrefix]

private lemma coordSum_le_shiftPrefix (p : List (ℕ × ℕ)) :
    coordSum p ≤ coordSum (shiftPrefix p) := by
  rcases p with _ | ⟨⟨n₀, i₀⟩, rest⟩
  · simp [shiftPrefix]
  · simp only [shiftPrefix, coordSum_cons]
    omega

private lemma shiftOneItin_fin_ne_nil {p : List (ℕ × ℕ)} (hp : p ≠ []) (n : ℕ)
    (r : Set.Ioc (0 : ℝ) 1) : shiftOneItin (.fin p n r) = .fin (shiftPrefix p) n r := by
  rcases p with _ | ⟨⟨n₀, i₀⟩, rest⟩
  · exact absurd rfl hp
  · simp [shiftPrefix]

private lemma shiftOneItin_itinOfStarCenter_ne_nil {p : List (ℕ × ℕ)} (hp : p ≠ []) :
    shiftOneItin (itinOfStarCenter p) = itinOfStarCenter (shiftPrefix p) := by
  rcases p with _ | ⟨⟨n₀, i₀⟩, rest⟩
  · exact absurd rfl hp
  · cases rest with
    | nil => exact shiftOneItin_itinOfStarCenter_nil n₀ i₀
    | cons b tl =>
      exact shiftOneItin_itinOfStarCenter_cons n₀ i₀ (b :: tl) (List.cons_ne_nil b tl)

private lemma evalItin_itinOfStarCenter' (p : List (ℕ × ℕ)) :
    evalItin (itinOfStarCenter p) = starCenter p := by
  rw [← coe_itinEquiv, coe_itinOfStarCenter]

private lemma shiftOneInfSeq_prefix_eq {σ : ℕ → ℕ × ℕ} :
    ∀ idx : ℕ, 1 ≤ idx →
      prefixOf (shiftOneInfSeq σ) idx = shiftPrefix (prefixOf σ idx) ∧
        ∀ t : ℕ, shiftOneInfSeq σ (idx + t) = σ (idx + t) := by
  intro idx hidx
  induction idx with
  | zero => omega
  | succ idx ih =>
    rcases idx with _ | idx'
    · rw [prefixOf_succ, prefixOf_zero, List.nil_append, prefixOf_succ, prefixOf_zero,
        List.nil_append, shiftOneInfSeq_zero]
      refine ⟨by rfl, fun t ↦ ?_⟩
      rw [Nat.add_comm 1 t]
      exact shiftOneInfSeq_succ σ t
    · obtain ⟨ih_pref, ih_tail⟩ := ih (by omega)
      have hcur : shiftOneInfSeq σ (idx' + 1) = σ (idx' + 1) := by
        simpa using ih_tail 0
      refine ⟨?_, fun t ↦ ?_⟩
      · rw [prefixOf_succ, ih_pref, hcur]
        conv_rhs =>
          rw [prefixOf_succ, shiftPrefix_append (prefixOf_ne_nil (Nat.succ_pos idx')) _]
      · rw [Nat.add_assoc, ih_tail (1 + t)]

private lemma shiftOne_retractFin_bound {k rem : ℕ} (acc s : List (ℕ × ℕ)) (n : ℕ)
    (r : Set.Ioc (0 : ℝ) 1) (hne : acc ≠ []) (hlen : acc.length + rem = k + 1) :
    dist (evalItin (shiftOneItin (retractFin rem (2 ^ k) acc s n r)))
        (evalItin (shiftOneItin (.fin (acc ++ s) n r))) ≤
      8 * (1 / 2 : ℝ) ^ k := by
  have h8 : (0 : ℝ) ≤ 8 * (1 / 2 : ℝ) ^ k := by positivity
  induction rem generalizing acc s with
  | zero =>
    have happ_ne : acc ++ s ≠ [] := List.append_ne_nil_of_left_ne_nil hne s
    rw [retractFin_zero, shiftOneItin_itinOfStarCenter_ne_nil hne, evalItin_itinOfStarCenter',
      shiftOneItin_fin_ne_nil happ_ne, shiftPrefix_append hne s, evalItin_fin]
    have hsp_len : (shiftPrefix acc).length = acc.length := shiftPrefix_length acc
    have hsp_cs := coordSum_le_shiftPrefix acc
    exact dist_le_eight_pow_of_mem_starCone (shiftPrefix_ne_nil hne) (by omega)
      (starCenter_mem_starCone _)
      (starCone_append_subset _ s (beamAt_segment_subset_starCone _ n
        ((beamAt _ n).point_mem_segment ⟨r.2.1.le, r.2.2⟩)))
  | succ rem ih =>
    cases s with
    | nil =>
      rw [retractFin_succ_nil, List.append_nil]
      by_cases hn : n < 2 ^ k
      · simp only [hn, ↓reduceIte, dist_self]; exact h8
      · simp only [hn, ↓reduceIte, shiftOneItin_itinOfStarCenter_ne_nil hne,
          evalItin_itinOfStarCenter', shiftOneItin_fin_ne_nil hne, evalItin_fin]
        have hk_le : k < 2 ^ k := Nat.lt_two_pow_self
        have hn_ge : 2 ^ k ≤ n := not_lt.mp hn
        exact dist_le_eight_pow_of_mem_beamCone (by omega)
          ((beamAt _ n).segment_subset_cone (starCenter_mem_beamAt_segment _ n))
          ((beamAt _ n).segment_subset_cone ((beamAt _ n).point_mem_segment ⟨r.2.1.le, r.2.2⟩))
    | cons a rest =>
      rcases a with ⟨n₀, i₀⟩
      rw [retractFin_succ_cons]
      by_cases hn₀ : n₀ < 2 ^ k
      · by_cases hi₀ : i₀ < 2 ^ k
        · simp only [hn₀, hi₀, ↓reduceIte]
          simpa [List.append_assoc] using ih (acc ++ [(n₀, i₀)]) rest
            (List.append_ne_nil_of_left_ne_nil hne [(n₀, i₀)]) (by simp; omega)
        · have happ_ne : acc ++ (n₀, i₀) :: rest ≠ [] := List.append_ne_nil_of_left_ne_nil hne _
          simp only [hn₀, hi₀, ↓reduceIte, shiftOneItin_fin_ne_nil hne,
            shiftOneItin_fin_ne_nil happ_ne, evalItin_fin]
          have h1 : (beamAt (shiftPrefix acc) n₀).point (dyadicSeq i₀) ∈
              starCone (shiftPrefix acc ++ [(n₀, i₀)]) := by
            rw [← Beam.childCenter_def, ← starCenter_append_singleton]
            exact starCenter_mem_starCone _
          have h2 : (beamAt (shiftPrefix (acc ++ (n₀, i₀) :: rest)) n).point r.1 ∈
              starCone (shiftPrefix acc ++ [(n₀, i₀)]) := by
            have hsub : shiftPrefix (acc ++ (n₀, i₀) :: rest) =
                (shiftPrefix acc ++ [(n₀, i₀)]) ++ rest := by
              rw [shiftPrefix_append hne, List.append_assoc]; rfl
            rw [hsub]
            exact starCone_append_subset (shiftPrefix acc ++ [(n₀, i₀)]) rest
              (beamAt_segment_subset_starCone _ n
                ((beamAt _ n).point_mem_segment ⟨r.2.1.le, r.2.2⟩))
          have hcs : coordSum (shiftPrefix acc ++ [(n₀, i₀)]) =
              coordSum (shiftPrefix acc) + n₀ + i₀ := by
            rw [coordSum_append, coordSum_cons, coordSum_nil]; omega
          have hk_le : k < 2 ^ k := Nat.lt_two_pow_self
          have hi_ge : 2 ^ k ≤ i₀ := not_lt.mp hi₀
          exact dist_le_eight_pow_of_mem_starCone
            (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
            (by rw [List.length_append, List.length_singleton, hcs]; omega) h1 h2
      · have happ_ne : acc ++ (n₀, i₀) :: rest ≠ [] := List.append_ne_nil_of_left_ne_nil hne _
        simp only [hn₀, ↓reduceIte, shiftOneItin_itinOfStarCenter_ne_nil hne,
          evalItin_itinOfStarCenter', shiftOneItin_fin_ne_nil happ_ne, evalItin_fin]
        have h2 : (beamAt (shiftPrefix (acc ++ (n₀, i₀) :: rest)) n).point r.1 ∈
            (beamAt (shiftPrefix acc) n₀).cone := by
          have hsub : shiftPrefix (acc ++ (n₀, i₀) :: rest) =
              (shiftPrefix acc ++ [(n₀, i₀)]) ++ rest := by
            rw [shiftPrefix_append hne, List.append_assoc]; rfl
          rw [hsub]
          exact starCone_cons_subset_cone (shiftPrefix acc) n₀ i₀
            (starCone_append_subset (shiftPrefix acc ++ [(n₀, i₀)]) rest
              (beamAt_segment_subset_starCone _ n
                ((beamAt _ n).point_mem_segment ⟨r.2.1.le, r.2.2⟩)))
        have hk_le : k < 2 ^ k := Nat.lt_two_pow_self
        have hn_ge : 2 ^ k ≤ n₀ := not_lt.mp hn₀
        exact dist_le_eight_pow_of_mem_beamCone (by omega)
          ((beamAt _ n₀).segment_subset_cone (starCenter_mem_beamAt_segment _ n₀)) h2

private lemma shiftOne_retractInf_bound {k : ℕ} :
    ∀ (rem idx : ℕ) (σ : ℕ → ℕ × ℕ),
      1 ≤ idx → idx + rem = k + 1 →
      dist (evalItin (shiftOneItin (retractInf rem (2 ^ k) (prefixOf σ idx) σ idx)))
          (evalInf (shiftOneInfSeq σ)) ≤
        8 * (1 / 2 : ℝ) ^ k
  | 0, idx, σ, hidx, hlen => by
    have hne : prefixOf σ idx ≠ [] := prefixOf_ne_nil hidx
    rw [retractInf_zero, shiftOneItin_itinOfStarCenter_ne_nil hne, evalItin_itinOfStarCenter']
    obtain ⟨hpref, _⟩ := shiftOneInfSeq_prefix_eq idx hidx
    have h2 : evalInf (shiftOneInfSeq σ) ∈ starCone (shiftPrefix (prefixOf σ idx)) := by
      have hm := evalInf_mem_starCone (shiftOneInfSeq σ) idx
      rwa [hpref] at hm
    have hsp_len : (shiftPrefix (prefixOf σ idx)).length = idx := by
      rw [shiftPrefix_length, prefixOf_length]
    exact dist_le_eight_pow_of_mem_starCone (shiftPrefix_ne_nil hne) (by omega)
      (starCenter_mem_starCone _) h2
  | rem + 1, idx, σ, hidx, hlen => by
    have hne : prefixOf σ idx ≠ [] := prefixOf_ne_nil hidx
    rw [retractInf_succ]
    by_cases h1 : (σ idx).1 < 2 ^ k
    · by_cases h2 : (σ idx).2 < 2 ^ k
      · simp only [h1, h2, ↓reduceIte]
        simpa [prefixOf_succ] using
          shiftOne_retractInf_bound rem (idx + 1) σ (by omega) (by omega)
      · simp only [h1, h2, ↓reduceIte, shiftOneItin_fin_ne_nil hne, evalItin_fin]
        obtain ⟨hpref, htail⟩ := shiftOneInfSeq_prefix_eq idx hidx
        have hc1 : (beamAt (shiftPrefix (prefixOf σ idx)) (σ idx).1).point (dyadicSeq (σ idx).2) ∈
            starCone (shiftPrefix (prefixOf σ idx) ++ [σ idx]) := by
          rw [← Beam.childCenter_def, ← starCenter_append_singleton]
          exact starCenter_mem_starCone _
        have hc2 : evalInf (shiftOneInfSeq σ) ∈
            starCone (shiftPrefix (prefixOf σ idx) ++ [σ idx]) := by
          have hm := evalInf_mem_starCone (shiftOneInfSeq σ) (idx + 1)
          have hlast : shiftOneInfSeq σ idx = σ idx := by simpa using htail 0
          rw [prefixOf_succ, hpref, hlast] at hm
          exact hm
        have hcs : coordSum (shiftPrefix (prefixOf σ idx) ++ [σ idx]) =
            coordSum (shiftPrefix (prefixOf σ idx)) + (σ idx).1 + (σ idx).2 := by
          rw [coordSum_append, coordSum_cons, coordSum_nil]; omega
        have hk_le : k < 2 ^ k := Nat.lt_two_pow_self
        have hi_ge : 2 ^ k ≤ (σ idx).2 := not_lt.mp h2
        exact dist_le_eight_pow_of_mem_starCone
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
          (by rw [List.length_append, List.length_singleton, hcs]; omega) hc1 hc2
    · simp only [h1, ↓reduceIte, shiftOneItin_itinOfStarCenter_ne_nil hne,
        evalItin_itinOfStarCenter']
      obtain ⟨hpref, htail⟩ := shiftOneInfSeq_prefix_eq idx hidx
      have hc2 : evalInf (shiftOneInfSeq σ) ∈
          (beamAt (shiftPrefix (prefixOf σ idx)) (σ idx).1).cone := by
        have hm := evalInf_mem_starCone (shiftOneInfSeq σ) (idx + 1)
        have hlast : shiftOneInfSeq σ idx = σ idx := by simpa using htail 0
        rw [prefixOf_succ, hpref, hlast] at hm
        exact starCone_cons_subset_cone (shiftPrefix (prefixOf σ idx)) (σ idx).1 (σ idx).2 hm
      have hk_le : k < 2 ^ k := Nat.lt_two_pow_self
      have hn_ge : 2 ^ k ≤ (σ idx).1 := not_lt.mp h1
      exact dist_le_eight_pow_of_mem_beamCone (by omega)
        ((beamAt _ _).segment_subset_cone (starCenter_mem_beamAt_segment _ _)) hc2

/-- Uniform approximation distance bound between `shiftOne ∘ retract (k + 1) (2 ^ k)` and
`shiftOne`. -/
theorem dist_shiftOne_retract_le (k : ℕ) (x : DInfty) :
    dist (shiftOne (retract (k + 1) (2 ^ k) x)) (shiftOne x) ≤ 8 * (1 / 2 : ℝ) ^ k := by
  have h8 : (0 : ℝ) ≤ 8 * (1 / 2 : ℝ) ^ k := by positivity
  have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
  rw [Subtype.dist_eq]
  rcases hι : itinEquiv.symm x with ⟨⟩ | ⟨p, n, r⟩ | ⟨σ⟩
  · have hx_eq : x = itinEquiv .origin := by rw [← hι]; simp
    rw [hx_eq, retract_itinEquiv, shiftOne_itinEquiv, shiftOne_itinEquiv,
      retractItin_origin, dist_self]
    exact h8
  · have hx_eq : x = itinEquiv (.fin p n r) := by rw [← hι]; simp
    rw [hx_eq, retract_itinEquiv, shiftOne_itinEquiv, shiftOne_itinEquiv, coe_itinEquiv,
      coe_itinEquiv, retractItin_fin]
    cases p with
    | nil =>
      rw [retractFin_succ_nil]
      by_cases hn : n < 2 ^ k
      · simp only [hn, ↓reduceIte, dist_self]; exact h8
      · simp only [hn, ↓reduceIte, itinOfStarCenter_nil, shiftOneItin_origin, evalItin_origin,
          shiftOneItin_fin_nil, evalItin_fin]
        have hn_ge : 2 ^ k ≤ n := not_lt.mp hn
        exact dist_zero_cone_le (by omega) ((beamAt [] (n + 1)).segment_subset_cone
          ((beamAt [] (n + 1)).point_mem_segment ⟨r.2.1.le, r.2.2⟩))
    | cons a rest =>
      rcases a with ⟨n₀, i₀⟩
      rw [retractFin_succ_cons]
      by_cases hn₀ : n₀ < 2 ^ k
      · by_cases hi₀ : i₀ < 2 ^ k
        · simp only [hn₀, hi₀, ↓reduceIte]
          simpa [List.append_assoc] using
            shiftOne_retractFin_bound (k := k) [(n₀, i₀)] rest n r (List.cons_ne_nil _ _)
              (by simp; omega)
        · simp only [hn₀, hi₀, ↓reduceIte, shiftOneItin_fin_nil, shiftOneItin_fin_cons,
            evalItin_fin]
          have h1 : (beamAt [] (n₀ + 1)).point (dyadicSeq i₀) ∈ starCone [(n₀ + 1, i₀)] := by
            rw [← Beam.childCenter_def, ← List.nil_append [(n₀ + 1, i₀)],
              ← starCenter_append_singleton]
            exact starCenter_mem_starCone _
          have h2 : (beamAt ((n₀ + 1, i₀) :: rest) n).point r.1 ∈ starCone [(n₀ + 1, i₀)] :=
            starCone_append_subset [(n₀ + 1, i₀)] rest
              (beamAt_segment_subset_starCone _ n
                ((beamAt _ n).point_mem_segment ⟨r.2.1.le, r.2.2⟩))
          have hi_ge : 2 ^ k ≤ i₀ := not_lt.mp hi₀
          exact dist_le_eight_pow_of_mem_starCone (List.cons_ne_nil _ _)
            (by rw [List.length_singleton, coordSum_cons, coordSum_nil]; omega) h1 h2
      · simp only [hn₀, ↓reduceIte, itinOfStarCenter_nil, shiftOneItin_origin, evalItin_origin,
          shiftOneItin_fin_cons, evalItin_fin]
        have hn_ge : 2 ^ k ≤ n₀ := not_lt.mp hn₀
        have hc : (beamAt ((n₀ + 1, i₀) :: rest) n).point r.1 ∈ (beamAt [] (n₀ + 1)).cone :=
          starCone_cons_subset_cone [] (n₀ + 1) i₀
            (starCone_append_subset [(n₀ + 1, i₀)] rest
              (beamAt_segment_subset_starCone _ n
                ((beamAt _ n).point_mem_segment ⟨r.2.1.le, r.2.2⟩)))
        exact dist_zero_cone_le (by omega) hc
  · have hx_eq : x = itinEquiv (.inf σ) := by rw [← hι]; simp
    rw [hx_eq, retract_itinEquiv, shiftOne_itinEquiv, shiftOne_itinEquiv, coe_itinEquiv,
      coe_itinEquiv, retractItin_inf, shiftOneItin_inf, evalItin_inf, retractInf_succ]
    by_cases h1 : (σ 0).1 < 2 ^ k
    · by_cases h2 : (σ 0).2 < 2 ^ k
      · simp only [h1, h2, ↓reduceIte]
        have hp1 : prefixOf σ 1 = [] ++ [σ 0] := by rw [prefixOf_succ, prefixOf_zero]
        have hbound := shiftOne_retractInf_bound (k := k) k 1 σ le_rfl (Nat.add_comm 1 k)
        rwa [hp1] at hbound
      · simp only [h1, h2, ↓reduceIte, shiftOneItin_fin_nil, evalItin_fin]
        have hc1 : (beamAt [] ((σ 0).1 + 1)).point (dyadicSeq (σ 0).2) ∈
            starCone [((σ 0).1 + 1, (σ 0).2)] := by
          rw [← Beam.childCenter_def, ← List.nil_append [((σ 0).1 + 1, (σ 0).2)],
            ← starCenter_append_singleton]
          exact starCenter_mem_starCone _
        have hc2 : evalInf (shiftOneInfSeq σ) ∈ starCone [((σ 0).1 + 1, (σ 0).2)] := by
          have hm := evalInf_mem_starCone (shiftOneInfSeq σ) 1
          rw [prefixOf_succ, prefixOf_zero, List.nil_append, shiftOneInfSeq_zero] at hm
          exact hm
        have hi_ge : 2 ^ k ≤ (σ 0).2 := not_lt.mp h2
        exact dist_le_eight_pow_of_mem_starCone (List.cons_ne_nil _ _)
          (by rw [List.length_singleton, coordSum_cons, coordSum_nil]; omega) hc1 hc2
    · simp only [h1, ↓reduceIte, itinOfStarCenter_nil, shiftOneItin_origin, evalItin_origin]
      have hn_ge : 2 ^ k ≤ (σ 0).1 := not_lt.mp h1
      have hc : evalInf (shiftOneInfSeq σ) ∈ (beamAt [] ((σ 0).1 + 1)).cone := by
        have hm := evalInf_mem_starCone (shiftOneInfSeq σ) 1
        rw [prefixOf_succ, prefixOf_zero, List.nil_append, shiftOneInfSeq_zero] at hm
        exact starCone_cons_subset_cone [] ((σ 0).1 + 1) (σ 0).2 hm
      exact dist_zero_cone_le (by omega) hc

/-- Continuity of the right-inverse shift `shiftOne : DInfty → DInfty`. -/
theorem continuous_shiftOne : Continuous shiftOne := by
  have hlim : TendstoUniformly (fun k : ℕ ↦ shiftOne ∘ retract (k + 1) (2 ^ k)) shiftOne atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have htend : Tendsto (fun k : ℕ ↦ 8 * (1 / 2 : ℝ) ^ k) atTop (nhds 0) := by
      have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (tendsto_const_nhds (x := (8 : ℝ))).mul hpow
    obtain ⟨K, hK⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
    rw [eventually_atTop]
    refine ⟨K, fun k hk x ↦ ?_⟩
    rw [dist_comm]
    exact (dist_shiftOne_retract_le k x).trans_lt (hK k hk)
  exact hlim.continuous (Eventually.of_forall fun k ↦
    continuous_comp_retract_of_segment continuousOn_shiftOne_segment (k + 1) (2 ^ k)).frequently

end ContinuityOfShiftOne

section StepsOneToThreeAndInvariance

/-- **Step 1(i)** (`main.tex:416`): $f(B_0) = \{\mathbf{0}\}$. -/
theorem fMap_image_B0 :
    fMap '' (Subtype.val ⁻¹' (beamAt [] 0).segment : Set DInfty) = {originPt} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_singleton_iff]
    obtain ⟨t, ht, htx⟩ := (beamAt [] 0).mem_segment_iff_exists.mp hx
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [(beamAt [] 0).point_zero, beamAt_base_eq_starCenter, starCenter_nil] at htx
      have hx0 : x = originPt := Subtype.ext (htx.symm.trans originPt_coe.symm)
      rw [hx0, fMap_originPt]
    · have hxi : x = itinEquiv (.fin [] 0 ⟨t, ht0, ht.2⟩) :=
        Subtype.ext (by rw [coe_itinEquiv, evalItin_fin]; exact htx.symm)
      rw [hxi, fMap_itinEquiv, fItin_fin_nil_zero, itinEquiv_origin_eq]
  · rw [singleton_subset_iff]
    refine ⟨originPt, ?_, fMap_originPt⟩
    rw [mem_preimage, originPt_coe, ← starCenter_nil]
    exact starCenter_mem_beamAt_segment [] 0

/-- Coordinate formula for Step 1(ii) (`main.tex:417`): $f$ sends $(n + 1, t) \mapsto (n, t)$. -/
lemma fMap_beamAt_nil_succ (n : ℕ) (t : unitInterval) :
    (fMap ⟨(beamAt [] (n + 1)).point t.1, DUnionSet_subset_DInftySet
      (beamAt_segment_subset_DUnionSet [] (n + 1)
        ((beamAt [] (n + 1)).point_mem_segment t.2))⟩ : Plane) =
      (beamAt [] n).point t.1 := by
  rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
  · have ht_eq : (t : ℝ) = 0 := ht0.symm
    have hpt : (⟨(beamAt [] (n + 1)).point t.1, DUnionSet_subset_DInftySet
        (beamAt_segment_subset_DUnionSet [] (n + 1)
          ((beamAt [] (n + 1)).point_mem_segment t.2))⟩ : DInfty) = originPt := by
      apply Subtype.ext
      dsimp only
      rw [ht_eq, (beamAt [] (n + 1)).point_zero, beamAt_base_eq_starCenter, starCenter_nil,
        originPt_coe]
    rw [hpt, fMap_originPt, originPt_coe, ht_eq, (beamAt [] n).point_zero,
      beamAt_base_eq_starCenter, starCenter_nil]
  · have hpt : (⟨(beamAt [] (n + 1)).point t.1, DUnionSet_subset_DInftySet
        (beamAt_segment_subset_DUnionSet [] (n + 1)
          ((beamAt [] (n + 1)).point_mem_segment t.2))⟩ : DInfty) =
        itinEquiv (.fin [] (n + 1) ⟨t.1, ht0, t.2.2⟩) := by
      apply Subtype.ext; rw [coe_itinEquiv, evalItin_fin]
    rw [hpt, fMap_itinEquiv, fItin_fin_nil_succ, coe_itinEquiv, evalItin_fin]

private lemma shiftOne_beamAt_mem_succ (n : ℕ) {y : DInfty}
    (hy : y.1 ∈ (beamAt [] n).segment) :
    (shiftOne y).1 ∈ (beamAt [] (n + 1)).segment := by
  obtain ⟨t, ht, hty⟩ := (beamAt [] n).mem_segment_iff_exists.mp hy
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [(beamAt [] n).point_zero, beamAt_base_eq_starCenter, starCenter_nil] at hty
    have hy0 : y = originPt := Subtype.ext (hty.symm.trans originPt_coe.symm)
    rw [hy0, shiftOne_originPt, originPt_coe]
    exact starCenter_nil ▸ starCenter_mem_beamAt_segment [] (n + 1)
  · have hyi : y = itinEquiv (.fin [] n ⟨t, ht0, ht.2⟩) :=
      Subtype.ext (by rw [coe_itinEquiv, evalItin_fin]; exact hty.symm)
    rw [hyi, shiftOne_itinEquiv, shiftOneItin_fin_nil, coe_itinEquiv, evalItin_fin]
    exact (beamAt [] (n + 1)).point_mem_segment ⟨ht0.le, ht.2⟩

private lemma fMap_beamAt_succ_mem (n : ℕ) {x : DInfty}
    (hx : x.1 ∈ (beamAt [] (n + 1)).segment) :
    (fMap x).1 ∈ (beamAt [] n).segment ∧ shiftOne (fMap x) = x := by
  obtain ⟨t, ht, htx⟩ := (beamAt [] (n + 1)).mem_segment_iff_exists.mp hx
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [(beamAt [] (n + 1)).point_zero, beamAt_base_eq_starCenter, starCenter_nil] at htx
    have hx0 : x = originPt := Subtype.ext (htx.symm.trans originPt_coe.symm)
    rw [hx0, fMap_originPt, shiftOne_originPt, originPt_coe]
    exact ⟨starCenter_nil ▸ starCenter_mem_beamAt_segment [] n, rfl⟩
  · have hxi : x = itinEquiv (.fin [] (n + 1) ⟨t, ht0, ht.2⟩) :=
      Subtype.ext (by rw [coe_itinEquiv, evalItin_fin]; exact htx.symm)
    rw [hxi, fMap_itinEquiv, fItin_fin_nil_succ, shiftOne_itinEquiv, shiftOneItin_fin_nil]
    refine ⟨?_, rfl⟩
    rw [coe_itinEquiv, evalItin_fin]
    exact (beamAt [] n).point_mem_segment ⟨ht0.le, ht.2⟩

/-- **Step 1(ii)** (`main.tex:417`): for every $n \ge 0$, $fMap$ restricts to a homeomorphism
$B_{n+1} \xrightarrow{\sim} B_n$. -/
noncomputable def rootBeam_succ_homeomorph (n : ℕ) :
    (Subtype.val ⁻¹' (beamAt [] (n + 1)).segment : Set DInfty) ≃ₜ
      (Subtype.val ⁻¹' (beamAt [] n).segment : Set DInfty) where
  toFun x := ⟨fMap x.1, (fMap_beamAt_succ_mem n x.2).1⟩
  invFun y := ⟨shiftOne y.1, shiftOne_beamAt_mem_succ n y.2⟩
  left_inv x := Subtype.ext (fMap_beamAt_succ_mem n x.2).2
  right_inv y := Subtype.ext (fMap_shiftOne y.1)
  continuous_toFun :=
    (continuous_fMap.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_shiftOne.comp continuous_subtype_val).subtype_mk _

lemma rootBeam_succ_homeomorph_apply (n : ℕ)
    (x : (Subtype.val ⁻¹' (beamAt [] (n + 1)).segment : Set DInfty)) :
    (rootBeam_succ_homeomorph n x : DInfty) = fMap x.1 := by
  unfold rootBeam_succ_homeomorph; rfl

private lemma itin_of_mem_DLevel_succ {d : ℕ} {x : DInfty}
    (hx : x.1 ∈ DLevel (d + 1)) :
    x = originPt ∨ ∃ (p : List (ℕ × ℕ)) (n : ℕ) (r : Set.Ioc (0 : ℝ) 1),
      p.length ≤ d ∧ x = itinEquiv (.fin p n r) := by
  rw [mem_DLevel_iff] at hx
  rcases hx with ⟨h0, _⟩ | ⟨p, hp_lt, hzp⟩
  · exact absurd h0 (Nat.succ_ne_zero d)
  · obtain ⟨n, hseg⟩ := mem_starSet_iff.mp hzp
    obtain ⟨t, ht, htz⟩ := (beamAt p n).mem_segment_iff_exists.mp hseg
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [(beamAt p n).point_zero, beamAt_base_eq_starCenter] at htz
      cases p with
      | nil =>
        rw [starCenter_nil] at htz
        exact Or.inl (Subtype.ext (htz.symm.trans originPt_coe.symm))
      | cons hd tl =>
        have hne : hd :: tl ≠ [] := List.cons_ne_nil hd tl
        let q := (hd :: tl).dropLast
        let a := (hd :: tl).getLast hne
        have hq_len : q.length ≤ d := by
          have : q.length = (hd :: tl).length - 1 := List.length_dropLast
          omega
        have hpt : x = itinEquiv (.fin q a.1
            ⟨dyadicSeq a.2, dyadicSeq_pos a.2, (dyadicSeq_lt_one a.2).le⟩) := by
          apply Subtype.ext
          rw [coe_itinEquiv, evalItin_fin, ← Beam.childCenter_def, ← starCenter_append_singleton,
            ← Prod.eta a]
          change x.1 = starCenter (q ++ [a])
          have hqa : q ++ [a] = hd :: tl := List.dropLast_append_getLast hne
          rw [hqa]
          exact htz.symm
        exact Or.inr ⟨q, a.1, _, hq_len, hpt⟩
    · have hpt : x = itinEquiv (.fin p n ⟨t, ht0, ht.2⟩) := by
        apply Subtype.ext; rw [coe_itinEquiv, evalItin_fin]; exact htz.symm
      exact Or.inr ⟨p, n, ⟨t, ht0, ht.2⟩, by omega, hpt⟩

private lemma fin_mem_DLevel_succ {d : ℕ} {p : List (ℕ × ℕ)} (hp : p.length ≤ d) (n : ℕ)
    (r : Set.Ioc (0 : ℝ) 1) : (itinEquiv (.fin p n r) : Plane) ∈ DLevel (d + 1) := by
  rw [coe_itinEquiv, evalItin_fin, mem_DLevel_iff]
  exact Or.inr ⟨p, by omega, mem_starSet_iff.mpr
    ⟨n, (beamAt p n).point_mem_segment ⟨r.2.1.le, r.2.2⟩⟩⟩

/-- **Steps 1–3 strong invariance** (`main.tex:414, 431, 456`): every finite stage $D_{d+1}$
($d \ge 0$, in particular $D_1, D_2, D_3$) is strongly invariant under `fMap`. -/
theorem fMap_image_DLevel (d : ℕ) :
    fMap '' (Subtype.val ⁻¹' DLevel (d + 1) : Set DInfty) = Subtype.val ⁻¹' DLevel (d + 1) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rcases itin_of_mem_DLevel_succ hx with rfl | ⟨p, n, r, hp_len, rfl⟩
    · rw [fMap_originPt, mem_preimage, originPt_coe]
      exact zero_mem_DLevel (d + 1)
    · rw [mem_preimage, fMap_itinEquiv]
      rcases p with _ | ⟨⟨_ | n₀, i₀⟩, _ | ⟨⟨m, j⟩, rest⟩⟩
      · cases n with
        | zero =>
          rw [fItin_fin_nil_zero, itinEquiv_origin_eq, originPt_coe]
          exact zero_mem_DLevel _
        | succ n' => rw [fItin_fin_nil_succ]; exact fin_mem_DLevel_succ (by simp) n' r
      · rw [fItin_fin_singleton_zero]
        exact fin_mem_DLevel_succ (by simp) (n + dyadicExp i₀) r
      · rw [fItin_fin_cons_zero_cons]
        refine fin_mem_DLevel_succ ?_ n r
        simp only [List.length_cons] at hp_len ⊢; omega
      · rw [fItin_fin_cons_succ]
        refine fin_mem_DLevel_succ ?_ n r
        simp only [List.length_cons] at hp_len ⊢; omega
      · rw [fItin_fin_cons_succ]
        refine fin_mem_DLevel_succ ?_ n r
        simp only [List.length_cons] at hp_len ⊢; omega
  · intro x hx
    refine ⟨shiftOne x, ?_, fMap_shiftOne x⟩
    rcases itin_of_mem_DLevel_succ hx with rfl | ⟨p, n, r, hp_len, rfl⟩
    · rw [shiftOne_originPt, mem_preimage, originPt_coe]
      exact zero_mem_DLevel (d + 1)
    · rw [mem_preimage, shiftOne_itinEquiv]
      cases p with
      | nil => rw [shiftOneItin_fin_nil]; exact fin_mem_DLevel_succ (by simp) (n + 1) r
      | cons a rest =>
        rcases a with ⟨n₀, i₀⟩
        rw [shiftOneItin_fin_cons]
        exact fin_mem_DLevel_succ (by simpa using hp_len) n r

private lemma mem_DLevel2_branch_iff {n : ℕ} {x : DInfty} :
    x.1 ∈ (beamAt [] n).segment ∪ ⋃ i : ℕ, starSet [(n, i)] ↔
      x = originPt ∨ (∃ r, x = itinEquiv (.fin [] n r)) ∨
        ∃ i m r, x = itinEquiv (.fin [(n, i)] m r) := by
  constructor
  · rintro (hseg | hst)
    · obtain ⟨t, ht, htx⟩ := (beamAt [] n).mem_segment_iff_exists.mp hseg
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [(beamAt [] n).point_zero, beamAt_base_eq_starCenter, starCenter_nil] at htx
        exact Or.inl (Subtype.ext (htx.symm.trans originPt_coe.symm))
      · refine Or.inr (Or.inl ⟨⟨t, ht0, ht.2⟩, Subtype.ext ?_⟩)
        rw [coe_itinEquiv, evalItin_fin]; exact htx.symm
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hst
      obtain ⟨m, hseg⟩ := mem_starSet_iff.mp hxi
      obtain ⟨t, ht, htx⟩ := (beamAt [(n, i)] m).mem_segment_iff_exists.mp hseg
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [(beamAt [(n, i)] m).point_zero, beamAt_base_eq_starCenter,
          ← List.nil_append [(n, i)], starCenter_append_singleton, Beam.childCenter_def] at htx
        refine Or.inr (Or.inl ⟨⟨dyadicSeq i, dyadicSeq_pos i, (dyadicSeq_lt_one i).le⟩,
          Subtype.ext ?_⟩)
        rw [coe_itinEquiv, evalItin_fin]; exact htx.symm
      · refine Or.inr (Or.inr ⟨i, m, ⟨t, ht0, ht.2⟩, Subtype.ext ?_⟩)
        rw [coe_itinEquiv, evalItin_fin]; exact htx.symm
  · rintro (rfl | ⟨r, rfl⟩ | ⟨i, m, r, rfl⟩)
    · exact Or.inl (originPt_coe ▸ starCenter_nil ▸ starCenter_mem_beamAt_segment [] n)
    · rw [coe_itinEquiv, evalItin_fin]
      exact Or.inl ((beamAt [] n).point_mem_segment ⟨r.2.1.le, r.2.2⟩)
    · rw [coe_itinEquiv, evalItin_fin]
      exact Or.inr (mem_iUnion.mpr ⟨i, mem_starSet_iff.mpr
        ⟨m, (beamAt [(n, i)] m).point_mem_segment ⟨r.2.1.le, r.2.2⟩⟩⟩)

/-- **Step 2(i)** (`main.tex:434`): for $n \ge 0$, `fMap` restricts to a homeomorphism from
$B_{n+1} \cup \bigcup_i S_{(n+1, a_i)}$ onto $B_n \cup \bigcup_i S_{(n, a_i)}$. -/
noncomputable def DLevel2_branch_succ_homeomorph (n : ℕ) :
    (Subtype.val ⁻¹' ((beamAt [] (n + 1)).segment ∪ ⋃ i : ℕ, starSet [(n + 1, i)]) : Set DInfty) ≃ₜ
      (Subtype.val ⁻¹' ((beamAt [] n).segment ∪ ⋃ i : ℕ, starSet [(n, i)]) : Set DInfty) where
  toFun x := ⟨fMap x.1, by
    rcases mem_DLevel2_branch_iff.mp x.2 with hx | ⟨r, hx⟩ | ⟨i, m, r, hx⟩
    · rw [hx, fMap_originPt]
      exact mem_DLevel2_branch_iff.mpr (Or.inl rfl)
    · rw [hx, fMap_itinEquiv, fItin_fin_nil_succ]
      exact mem_DLevel2_branch_iff.mpr (Or.inr (Or.inl ⟨r, rfl⟩))
    · rw [hx, fMap_itinEquiv, fItin_fin_cons_succ]
      exact mem_DLevel2_branch_iff.mpr (Or.inr (Or.inr ⟨i, m, r, rfl⟩))⟩
  invFun y := ⟨shiftOne y.1, by
    rcases mem_DLevel2_branch_iff.mp y.2 with hy | ⟨r, hy⟩ | ⟨i, m, r, hy⟩
    · rw [hy, shiftOne_originPt]
      exact mem_DLevel2_branch_iff.mpr (Or.inl rfl)
    · rw [hy, shiftOne_itinEquiv, shiftOneItin_fin_nil]
      exact mem_DLevel2_branch_iff.mpr (Or.inr (Or.inl ⟨r, rfl⟩))
    · rw [hy, shiftOne_itinEquiv, shiftOneItin_fin_cons]
      exact mem_DLevel2_branch_iff.mpr (Or.inr (Or.inr ⟨i, m, r, rfl⟩))⟩
  left_inv x := Subtype.ext <| by
    dsimp only
    rcases mem_DLevel2_branch_iff.mp x.2 with hx | ⟨r, hx⟩ | ⟨i, m, r, hx⟩
    · rw [hx, fMap_originPt, shiftOne_originPt]
    · rw [hx, fMap_itinEquiv, fItin_fin_nil_succ, shiftOne_itinEquiv, shiftOneItin_fin_nil]
    · rw [hx, fMap_itinEquiv, fItin_fin_cons_succ, shiftOne_itinEquiv, shiftOneItin_fin_cons]
  right_inv y := Subtype.ext (fMap_shiftOne y.1)
  continuous_toFun := (continuous_fMap.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_shiftOne.comp continuous_subtype_val).subtype_mk _

private lemma mem_starSet_singleton_zero_iff {i : ℕ} {x : DInfty} :
    x.1 ∈ starSet [(0, i)] ↔
      x = itinEquiv (.fin [] 0 ⟨dyadicSeq i, dyadicSeq_pos i, (dyadicSeq_lt_one i).le⟩) ∨
        ∃ m r, x = itinEquiv (.fin [(0, i)] m r) := by
  constructor
  · intro hx
    obtain ⟨m, hseg⟩ := mem_starSet_iff.mp hx
    obtain ⟨t, ht, htx⟩ := (beamAt [(0, i)] m).mem_segment_iff_exists.mp hseg
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [(beamAt [(0, i)] m).point_zero, beamAt_base_eq_starCenter,
        ← List.nil_append [(0, i)], starCenter_append_singleton, Beam.childCenter_def] at htx
      exact Or.inl (Subtype.ext (by rw [coe_itinEquiv, evalItin_fin]; exact htx.symm))
    · exact Or.inr ⟨m, ⟨t, ht0, ht.2⟩,
        Subtype.ext (by rw [coe_itinEquiv, evalItin_fin]; exact htx.symm)⟩
  · rintro (rfl | ⟨m, r, rfl⟩)
    · rw [coe_itinEquiv, evalItin_fin, ← Beam.childCenter_def, ← starCenter_append_singleton,
        List.nil_append]
      exact starCenter_mem_starSet [(0, i)]
    · rw [coe_itinEquiv, evalItin_fin]
      exact mem_starSet_iff.mpr ⟨m, (beamAt [(0, i)] m).point_mem_segment ⟨r.2.1.le, r.2.2⟩⟩

private lemma mem_iUnion_beam_ge_iff {l : ℕ} {y : DInfty} :
    y.1 ∈ ⋃ (j : ℕ), ⋃ (_ : l ≤ j), (beamAt [] j).segment ↔
      y = originPt ∨ ∃ j r, l ≤ j ∧ y = itinEquiv (.fin [] j r) := by
  constructor
  · intro hy
    obtain ⟨j, hj, hseg⟩ := mem_iUnion₂.mp hy
    obtain ⟨t, ht, hty⟩ := (beamAt [] j).mem_segment_iff_exists.mp hseg
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [(beamAt [] j).point_zero, beamAt_base_eq_starCenter, starCenter_nil] at hty
      exact Or.inl (Subtype.ext (hty.symm.trans originPt_coe.symm))
    · exact Or.inr ⟨j, ⟨t, ht0, ht.2⟩, hj,
        Subtype.ext (by rw [coe_itinEquiv, evalItin_fin]; exact hty.symm)⟩
  · rintro (rfl | ⟨j, r, hj, rfl⟩)
    · rw [originPt_coe]
      exact mem_iUnion₂.mpr ⟨l, le_rfl, starCenter_nil ▸ starCenter_mem_beamAt_segment [] l⟩
    · rw [coe_itinEquiv, evalItin_fin]
      exact mem_iUnion₂.mpr ⟨j, hj, (beamAt [] j).point_mem_segment ⟨r.2.1.le, r.2.2⟩⟩

/-- **Step 2(ii)** (`main.tex:439-441`): for each $i \in \mathbb{N}$ with $a_i = p / 2^l$
(`l = dyadicExp i`), `fMap` restricts to a homeomorphism
$S_{(0, a_i)} \simeq_t \bigcup_{j \ge l} B_j$. -/
noncomputable def starSet_singleton_zero_homeomorph (i : ℕ) :
    (Subtype.val ⁻¹' starSet [(0, i)] : Set DInfty) ≃ₜ
      (Subtype.val ⁻¹' ⋃ (j : ℕ), ⋃ (_ : dyadicExp i ≤ j), (beamAt [] j).segment :
        Set DInfty) := by
  let A : Set DInfty := Subtype.val ⁻¹' starSet [(0, i)]
  let B : Set DInfty := Subtype.val ⁻¹' ⋃ (j : ℕ), ⋃ (_ : dyadicExp i ≤ j), (beamAt [] j).segment
  have hA_comp : IsCompact A :=
    ((isClosed_starSet [(0, i)]).preimage continuous_subtype_val).isCompact
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA_comp
  let fA : A → B := fun x ↦ ⟨fMap x.1, by
    rcases mem_starSet_singleton_zero_iff.mp x.2 with hx | ⟨m, r, hx⟩
    · rw [hx, fMap_itinEquiv, fItin_fin_nil_zero, itinEquiv_origin_eq]
      exact mem_iUnion_beam_ge_iff.mpr (Or.inl rfl)
    · rw [hx, fMap_itinEquiv, fItin_fin_singleton_zero]
      exact mem_iUnion_beam_ge_iff.mpr (Or.inr ⟨m + dyadicExp i, r, by omega, rfl⟩)⟩
  have hfA_cont : Continuous fA := (continuous_fMap.comp continuous_subtype_val).subtype_mk _
  have hfA_bij : Function.Bijective fA := by
    constructor
    · intro x₁ x₂ heq
      have hf_eq : fMap x₁.1 = fMap x₂.1 := congrArg Subtype.val heq
      rcases mem_starSet_singleton_zero_iff.mp x₁.2 with h1 | ⟨m₁, r₁, h1⟩ <;>
        rcases mem_starSet_singleton_zero_iff.mp x₂.2 with h2 | ⟨m₂, r₂, h2⟩
      · exact Subtype.ext (h1.trans h2.symm)
      · exfalso
        rw [h1, h2, fMap_itinEquiv, fMap_itinEquiv, fItin_fin_nil_zero, fItin_fin_singleton_zero]
          at hf_eq
        have hinj := itinEquiv.injective hf_eq
        simp at hinj
      · exfalso
        rw [h1, h2, fMap_itinEquiv, fMap_itinEquiv, fItin_fin_singleton_zero, fItin_fin_nil_zero]
          at hf_eq
        have hinj := itinEquiv.injective hf_eq
        simp at hinj
      · rw [h1, h2, fMap_itinEquiv, fMap_itinEquiv, fItin_fin_singleton_zero,
          fItin_fin_singleton_zero] at hf_eq
        have hinj := itinEquiv.injective hf_eq
        simp only [DendriteItin.fin.injEq, true_and] at hinj
        have hm : m₁ = m₂ := by omega
        subst hm
        rw [hinj.2] at h1
        exact Subtype.ext (h1.trans h2.symm)
    · intro y
      rcases mem_iUnion_beam_ge_iff.mp y.2 with hy | ⟨j, r, hj, hy⟩
      · refine ⟨⟨itinEquiv (.fin [] 0 ⟨dyadicSeq i, dyadicSeq_pos i, (dyadicSeq_lt_one i).le⟩),
          mem_starSet_singleton_zero_iff.mpr (Or.inl rfl)⟩, ?_⟩
        apply Subtype.ext
        dsimp [fA]
        rw [hy, fMap_itinEquiv, fItin_fin_nil_zero, itinEquiv_origin_eq]
      · refine ⟨⟨itinEquiv (.fin [(0, i)] (j - dyadicExp i) r),
          mem_starSet_singleton_zero_iff.mpr (Or.inr ⟨j - dyadicExp i, r, rfl⟩)⟩, ?_⟩
        apply Subtype.ext
        dsimp [fA]
        rw [hy, fMap_itinEquiv, fItin_fin_singleton_zero, Nat.sub_add_cancel hj]
  exact (Equiv.ofBijective fA hfA_bij).toHomeomorphOfContinuousClosed
    hfA_cont hfA_cont.isClosedMap

lemma starSet_singleton_zero_homeomorph_apply (i : ℕ)
    (x : (Subtype.val ⁻¹' starSet [(0, i)] : Set DInfty)) :
    (starSet_singleton_zero_homeomorph i x : DInfty) = fMap x.1 := by
  unfold starSet_singleton_zero_homeomorph; rfl

/-- **Step 3(i)** (`main.tex:458-460`): coordinate formula for $n \ge 1$ on $D_3 \setminus D_2$. -/
lemma fMap_step3_succ (n i m j t : ℕ) (r : Set.Ioc (0 : ℝ) 1) :
    fMap (itinEquiv (.fin [(n + 1, i), (m, j)] t r)) =
      itinEquiv (.fin [(n, i), (m, j)] t r) := by
  rw [fMap_itinEquiv, fItin_fin_cons_succ]

/-- **Step 3(ii)** (`main.tex:462-463`): coordinate formula for $n = 0$ on $D_3 \setminus D_2$. -/
lemma fMap_step3_zero (i m j t : ℕ) (r : Set.Ioc (0 : ℝ) 1) :
    fMap (itinEquiv (.fin [(0, i), (m, j)] t r)) =
      itinEquiv (.fin [(m + dyadicExp i, j)] t r) := by
  rw [fMap_itinEquiv, fItin_fin_cons_zero_cons]

private lemma exists_iterate_fItin_fin_nil (n : ℕ) (r : Set.Ioc (0 : ℝ) 1) :
    ∃ N : ℕ, 1 ≤ N ∧ fItin^[N] (.fin [] n r) = .origin := by
  induction n with
  | zero => exact ⟨1, le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨N, _, hN⟩ := ih
    exact ⟨N + 1, by omega, by rw [Function.iterate_succ_apply, fItin_fin_nil_succ, hN]⟩

private lemma fItin_iterate_fst (n₀ i₀ : ℕ) (rest : List (ℕ × ℕ)) (n : ℕ)
    (r : Set.Ioc (0 : ℝ) 1) :
    fItin^[n₀] (.fin ((n₀, i₀) :: rest) n r) = .fin ((0, i₀) :: rest) n r := by
  induction n₀ with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, fItin_fin_cons_succ, ih]

private lemma exists_iterate_fItin_fin_eq_origin :
    ∀ (len : ℕ) (p : List (ℕ × ℕ)) (n : ℕ) (r : Set.Ioc (0 : ℝ) 1),
      p.length = len → ∃ N : ℕ, 1 ≤ N ∧ fItin^[N] (.fin p n r) = .origin
  | 0, p, n, r, hlen => by
    have hp : p = [] := List.length_eq_zero_iff.mp hlen
    subst hp
    exact exists_iterate_fItin_fin_nil n r
  | len + 1, p, n, r, hlen => by
    rcases p with _ | ⟨⟨n₀, i₀⟩, rest⟩
    · simp at hlen
    · have hfst := fItin_iterate_fst n₀ i₀ rest n r
      cases rest with
      | nil =>
        obtain ⟨N, _, hN⟩ := exists_iterate_fItin_fin_nil (n + dyadicExp i₀) r
        refine ⟨N + (1 + n₀), by omega, ?_⟩
        rw [Function.iterate_add_apply, Function.iterate_add_apply, hfst, Function.iterate_one,
          fItin_fin_singleton_zero, hN]
      | cons b tl =>
        rcases b with ⟨m, j⟩
        have hrest_len : ((m + dyadicExp i₀, j) :: tl).length = len := by
          simp only [List.length_cons] at hlen ⊢
          omega
        obtain ⟨N, _, hN⟩ :=
          exists_iterate_fItin_fin_eq_origin len ((m + dyadicExp i₀, j) :: tl) n r hrest_len
        refine ⟨N + (1 + n₀), by omega, ?_⟩
        rw [Function.iterate_add_apply, Function.iterate_add_apply, hfst, Function.iterate_one,
          fItin_fin_cons_zero_cons, hN]

private lemma iterate_fMap_itinEquiv (N : ℕ) (ι : DendriteItin) :
    fMap^[N] (itinEquiv ι) = itinEquiv (fItin^[N] ι) := by
  induction N generalizing ι with
  | zero => simp
  | succ N ih => rw [Function.iterate_succ_apply, fMap_itinEquiv, ih, Function.iterate_succ_apply]

/-- Every point $x \in \bigcup_{n=1}^\infty D_n$ reaches $\mathbf{0}$ in finitely many iterates
under `fMap`. -/
theorem exists_iterate_fMap_eq_origin_of_mem_DUnionSet {x : DInfty} (hx : x.1 ∈ DUnionSet) :
    ∃ N : ℕ, 1 ≤ N ∧ fMap^[N] x = originPt := by
  rw [DUnionSet_eq_iUnion_DLevel, mem_iUnion] at hx
  obtain ⟨d, hxd⟩ := hx
  rcases itin_of_mem_DLevel_succ hxd with rfl | ⟨p, n, r, _, rfl⟩
  · exact ⟨1, le_rfl, by simp⟩
  · obtain ⟨N, hN1, hN⟩ := exists_iterate_fItin_fin_eq_origin p.length p n r rfl
    exact ⟨N, hN1, by rw [iterate_fMap_itinEquiv, hN, itinEquiv_origin_eq]⟩

/-- For every point $x \in \bigcup_{n=1}^\infty D_n$, $\omega(x, f) = \{\mathbf{0}\}$. -/
theorem discreteOmegaLimit_fMap_eq_origin_of_mem_DUnionSet {x : DInfty} (hx : x.1 ∈ DUnionSet) :
    discreteOmegaLimit fMap x = {originPt} := by
  obtain ⟨N, hN1, hN⟩ := exists_iterate_fMap_eq_origin_of_mem_DUnionSet hx
  have hge : ∀ m ≥ N, fMap^[m] x = originPt := fun m hm ↦ by
    rw [← Nat.sub_add_cancel hm, Function.iterate_add_apply, hN]
    clear hm
    induction (m - N) with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, fMap_originPt]
  ext y
  rw [PaperLib.Dynamics.mem_discreteOmegaLimit_iff_frequently_one_le, mem_singleton_iff]
  constructor
  · intro hy
    by_contra hne
    obtain ⟨U, V, hUo, _, hyU, h0V, hUV⟩ := t2_separation hne
    obtain ⟨m, hm, hym⟩ := hy U (hUo.mem_nhds hyU) N hN1
    rw [hge m hm] at hym
    exact disjoint_left.mp hUV hym h0V
  · rintro rfl U hU M _
    refine ⟨max N M, le_max_right N M, ?_⟩
    rw [hge (max N M) (le_max_left N M)]
    exact mem_of_mem_nhds hU

/-- **Steps 1(iii), 2(iii), 3(iii)** (`main.tex:418, 442, 464`): for every $d \in \mathbb{N}$ and
$x \in D_d$, $\omega(x, f) = \{\mathbf{0}\}$. -/
theorem discreteOmegaLimit_fMap_eq_origin_of_mem_DLevel (d : ℕ) {x : DInfty}
    (hx : x.1 ∈ DLevel d) : discreteOmegaLimit fMap x = {originPt} :=
  discreteOmegaLimit_fMap_eq_origin_of_mem_DUnionSet (DLevel_subset_DUnionSet d hx)

end StepsOneToThreeAndInvariance

section Remark42Properties

lemma fMap_mem_branchE_of_succ {n : ℕ} {x : DInfty} (hx : x ∈ branchE (n + 1)) :
    fMap x ∈ branchE n ∧ shiftOne (fMap x) = x := by
  rw [mem_branchE_iff, mem_beamCone_itin_iff] at hx
  rcases hx with rfl | ⟨r, rfl⟩ | ⟨i, s, m, r, rfl⟩ | ⟨σ, hσ, rfl⟩
  · rw [itinOfStarCenter_nil, itinEquiv_origin_eq, fMap_originPt, shiftOne_originPt]
    exact ⟨originPt_mem_branchE n, rfl⟩
  · rw [fMap_itinEquiv, fItin_fin_nil_succ, shiftOne_itinEquiv, shiftOneItin_fin_nil]
    refine ⟨?_, rfl⟩
    rw [mem_branchE_iff, mem_beamCone_itin_iff]
    exact Or.inr (Or.inl ⟨r, rfl⟩)
  · simp only [List.nil_append]
    rw [fMap_itinEquiv, fItin_fin_cons_succ, shiftOne_itinEquiv, shiftOneItin_fin_cons]
    refine ⟨?_, rfl⟩
    rw [mem_branchE_iff, mem_beamCone_itin_iff]
    exact Or.inr (Or.inr (Or.inl ⟨i, s, m, r, rfl⟩))
  · have hσ0 : (σ 0).1 = n + 1 := by
      have hp := congrArg (fun l : List (ℕ × ℕ) ↦ l.head?) hσ
      simp only [List.length_nil, Nat.zero_add, prefixOf_succ, prefixOf_zero, List.nil_append,
        List.head?_cons, Option.some.injEq] at hp
      exact congrArg Prod.fst hp
    rw [fMap_itinEquiv, fItin_inf, shiftOne_itinEquiv, shiftOneItin_inf]
    refine ⟨?_, ?_⟩
    · rw [mem_branchE_iff, mem_beamCone_itin_iff]
      refine Or.inr (Or.inr (Or.inr ⟨fInfSeq σ, ?_, rfl⟩))
      rw [List.length_nil, List.nil_append, prefixOf_succ, prefixOf_zero, List.nil_append,
        fInfSeq_zero_of_succ hσ0]
    · congr 1
      apply congrArg DendriteItin.inf
      funext k
      cases k with
      | zero => rw [shiftOneInfSeq_zero, fInfSeq_zero_of_succ hσ0, ← hσ0]
      | succ k => rw [shiftOneInfSeq_succ, fInfSeq_succ_of_succ hσ0]

lemma shiftOne_mem_branchE_succ {n : ℕ} {y : DInfty} (hy : y ∈ branchE n) :
    shiftOne y ∈ branchE (n + 1) := by
  rw [mem_branchE_iff, mem_beamCone_itin_iff] at hy ⊢
  rcases hy with rfl | ⟨r, rfl⟩ | ⟨i, s, m, r, rfl⟩ | ⟨σ, hσ, rfl⟩
  · rw [itinOfStarCenter_nil, itinEquiv_origin_eq, shiftOne_originPt]
    exact Or.inl rfl
  · rw [shiftOne_itinEquiv, shiftOneItin_fin_nil]
    exact Or.inr (Or.inl ⟨r, rfl⟩)
  · simp only [List.nil_append]
    rw [shiftOne_itinEquiv, shiftOneItin_fin_cons]
    exact Or.inr (Or.inr (Or.inl ⟨i, s, m, r, by simp⟩))
  · have hσ0 : (σ 0).1 = n := by
      have hp := congrArg (fun l : List (ℕ × ℕ) ↦ l.head?) hσ
      simp only [List.length_nil, Nat.zero_add, prefixOf_succ, prefixOf_zero, List.nil_append,
        List.head?_cons, Option.some.injEq] at hp
      exact congrArg Prod.fst hp
    rw [shiftOne_itinEquiv, shiftOneItin_inf]
    refine Or.inr (Or.inr (Or.inr ⟨shiftOneInfSeq σ, ?_, rfl⟩))
    rw [List.length_nil, List.nil_append, prefixOf_succ, prefixOf_zero, List.nil_append,
      shiftOneInfSeq_zero, hσ0]

/-- **Remark 4.2(ii)** (`main.tex:481`): for each $n \ge 0$ (`n + 1 ≥ 1`), $f$ restricts to a
homeomorphism $E_{n+1} \xrightarrow{\sim} E_n$. -/
noncomputable def branchE_succ_homeomorph (n : ℕ) : branchE (n + 1) ≃ₜ branchE n where
  toFun x := ⟨fMap x.1, (fMap_mem_branchE_of_succ x.2).1⟩
  invFun y := ⟨shiftOne y.1, shiftOne_mem_branchE_succ y.2⟩
  left_inv x := Subtype.ext (fMap_mem_branchE_of_succ x.2).2
  right_inv y := Subtype.ext (fMap_shiftOne y.1)
  continuous_toFun := (continuous_fMap.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_shiftOne.comp continuous_subtype_val).subtype_mk _

lemma branchE_succ_homeomorph_apply (n : ℕ) (x : branchE (n + 1)) :
    (branchE_succ_homeomorph n x : DInfty) = fMap x.1 := by
  unfold branchE_succ_homeomorph; rfl

lemma mem_iUnion_branchE_eq_univ (y : DInfty) : ∃ n : ℕ, y ∈ branchE n := by
  by_cases hy0 : y = originPt
  · exact ⟨0, hy0 ▸ originPt_mem_branchE 0⟩
  · have hyc : y ∈ ({originPt}ᶜ : Set DInfty) := hy0
    rw [← iUnion_branchC_eq_compl, mem_iUnion] at hyc
    obtain ⟨n, hyn⟩ := hyc
    exact ⟨n, mem_branchE_iff.mpr (mem_branchC_iff.mp hyn).1⟩

lemma iterate_shiftOne_mem_branchE :
    ∀ (k n : ℕ) (y : DInfty), y ∈ branchE n → shiftOne^[k] y ∈ branchE (n + k)
  | 0, n, y, hy => by simpa using hy
  | k + 1, n, y, hy => by
    rw [Function.iterate_succ_apply', show n + (k + 1) = (n + k) + 1 by omega]
    exact shiftOne_mem_branchE_succ (iterate_shiftOne_mem_branchE k n y hy)

lemma iterate_fMap_mem_iUnion_branchE :
    ∀ (k n : ℕ) (x : DInfty), k ≤ n → x ∈ branchE n →
      fMap^[k] x ∈ branchE (n - k) ∧ shiftOne^[k] (fMap^[k] x) = x
  | 0, n, x, _, hx => by simpa using hx
  | k + 1, n, x, hkn, hx => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
    rw [Nat.add_comm 1 m] at hx
    obtain ⟨hf_mem, hf_left⟩ := fMap_mem_branchE_of_succ hx
    obtain ⟨ih_mem, ih_eq⟩ := iterate_fMap_mem_iUnion_branchE k m (fMap x) (by omega) hf_mem
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply fMap, show 1 + m - (k + 1) = m - k by omega]
      exact ih_mem
    · rw [Function.iterate_succ_apply' shiftOne, Function.iterate_succ_apply fMap, ih_eq, hf_left]

lemma iterate_fMap_iterate_shiftOne (k : ℕ) (y : DInfty) :
    fMap^[k] (shiftOne^[k] y) = y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply' shiftOne, Function.iterate_succ_apply fMap, fMap_shiftOne, ih]

/-- **Remark 4.2(iii)** (`main.tex:482`): for each $k \in \mathbb{N}$,
$\bigcup_{n=k}^\infty E_n$ is homeomorphic to $D_\infty$. -/
noncomputable def iUnion_branchE_ge_homeomorph (k : ℕ) :
    (⋃ (n : ℕ), ⋃ (_ : k ≤ n), branchE n : Set DInfty) ≃ₜ DInfty where
  toFun x := fMap^[k] x.1
  invFun y := ⟨shiftOne^[k] y, by
    obtain ⟨n, hn⟩ := mem_iUnion_branchE_eq_univ y
    exact mem_iUnion₂.mpr ⟨n + k, Nat.le_add_left k n, iterate_shiftOne_mem_branchE k n y hn⟩⟩
  left_inv x := Subtype.ext <| by
    obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.mp x.2
    exact (iterate_fMap_mem_iUnion_branchE k n x.1 hn hxn).2
  right_inv y := iterate_fMap_iterate_shiftOne k y
  continuous_toFun := (continuous_fMap.iterate k).comp continuous_subtype_val
  continuous_invFun := ((continuous_shiftOne.iterate k).comp continuous_id).subtype_mk _

lemma iUnion_branchE_ge_homeomorph_apply (k : ℕ)
    (x : (⋃ (n : ℕ), ⋃ (_ : k ≤ n), branchE n : Set DInfty)) :
    iUnion_branchE_ge_homeomorph k x = fMap^[k] x.1 := by
  unfold iUnion_branchE_ge_homeomorph; rfl

/-- **Remark 4.2(iv)** (`main.tex:483`): $f(E_0) = \bigcup_{n=1}^\infty E_n$. -/
theorem fMap_image_branchE_zero :
    fMap '' branchE 0 = ⋃ (n : ℕ), ⋃ (_ : 1 ≤ n), branchE n := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_branchE_iff, mem_beamCone_itin_iff] at hx
    rcases hx with rfl | ⟨r, rfl⟩ | ⟨i, s, m, r, rfl⟩ | ⟨σ, hσ, rfl⟩
    · rw [itinOfStarCenter_nil, itinEquiv_origin_eq, fMap_originPt]
      exact mem_iUnion₂.mpr ⟨1, le_rfl, originPt_mem_branchE 1⟩
    · rw [fMap_itinEquiv, fItin_fin_nil_zero, itinEquiv_origin_eq]
      exact mem_iUnion₂.mpr ⟨1, le_rfl, originPt_mem_branchE 1⟩
    · simp only [List.nil_append]
      cases s with
      | nil =>
        rw [fMap_itinEquiv, fItin_fin_singleton_zero]
        refine mem_iUnion₂.mpr ⟨m + dyadicExp i,
          (one_le_dyadicExp i).trans (Nat.le_add_left _ m), ?_⟩
        rw [mem_branchE_iff, mem_beamCone_itin_iff]
        exact Or.inr (Or.inl ⟨r, rfl⟩)
      | cons b tl =>
        rcases b with ⟨k, j⟩
        rw [fMap_itinEquiv, fItin_fin_cons_zero_cons]
        refine mem_iUnion₂.mpr ⟨k + dyadicExp i,
          (one_le_dyadicExp i).trans (Nat.le_add_left _ k), ?_⟩
        rw [mem_branchE_iff, mem_beamCone_itin_iff]
        exact Or.inr (Or.inr (Or.inl ⟨j, tl, m, r, rfl⟩))
    · have hσ0 : (σ 0).1 = 0 := by
        have hp := congrArg (fun l : List (ℕ × ℕ) ↦ l.head?) hσ
        simp only [List.length_nil, Nat.zero_add, prefixOf_succ, prefixOf_zero, List.nil_append,
          List.head?_cons, Option.some.injEq] at hp
        exact congrArg Prod.fst hp
      rw [fMap_itinEquiv, fItin_inf]
      refine mem_iUnion₂.mpr ⟨(σ 1).1 + dyadicExp (σ 0).2,
        (one_le_dyadicExp _).trans (Nat.le_add_left _ _), ?_⟩
      rw [mem_branchE_iff, mem_beamCone_itin_iff]
      refine Or.inr (Or.inr (Or.inr ⟨fInfSeq σ, ?_, rfl⟩))
      rw [List.length_nil, List.nil_append, prefixOf_succ, prefixOf_zero, List.nil_append,
        fInfSeq_zero_of_zero hσ0]
  · intro y hy
    obtain ⟨n, hn, hyn⟩ := mem_iUnion₂.mp hy
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 1 k] at hyn
    have hexp0 : dyadicExp 0 = 1 := by simp [dyadicExp_def]
    rw [mem_branchE_iff, mem_beamCone_itin_iff] at hyn
    rcases hyn with rfl | ⟨r, rfl⟩ | ⟨j, tl, m, r, rfl⟩ | ⟨σ, hσ, rfl⟩
    · rw [itinOfStarCenter_nil, itinEquiv_origin_eq]
      exact ⟨originPt, originPt_mem_branchE 0, fMap_originPt⟩
    · refine ⟨itinEquiv (.fin [(0, 0)] k r), ?_, ?_⟩
      · rw [mem_branchE_iff, mem_beamCone_itin_iff]
        exact Or.inr (Or.inr (Or.inl ⟨0, [], k, r, rfl⟩))
      · rw [fMap_itinEquiv, fItin_fin_singleton_zero, hexp0]
    · simp only [List.nil_append]
      refine ⟨itinEquiv (.fin ((0, 0) :: (k, j) :: tl) m r), ?_, ?_⟩
      · rw [mem_branchE_iff, mem_beamCone_itin_iff]
        exact Or.inr (Or.inr (Or.inl ⟨0, (k, j) :: tl, m, r, rfl⟩))
      · rw [fMap_itinEquiv, fItin_fin_cons_zero_cons, hexp0]
    · have hσ0 : (σ 0).1 = k + 1 := by
        have hp := congrArg (fun l : List (ℕ × ℕ) ↦ l.head?) hσ
        simp only [List.length_nil, Nat.zero_add, prefixOf_succ, prefixOf_zero, List.nil_append,
          List.head?_cons, Option.some.injEq] at hp
        exact congrArg Prod.fst hp
      let τ : ℕ → ℕ × ℕ := fun t ↦
        match t with
        | 0 => (0, 0)
        | 1 => (k, (σ 0).2)
        | t' + 2 => σ (t' + 1)
      have hτ_f : fInfSeq τ = σ := by
        funext t
        cases t with
        | zero =>
          rw [fInfSeq_zero_of_zero rfl]
          dsimp [τ]
          rw [hexp0]
          exact Prod.ext hσ0.symm rfl
        | succ t' =>
          rw [fInfSeq_succ_of_zero rfl]
      refine ⟨itinEquiv (.inf τ), ?_, ?_⟩
      · rw [mem_branchE_iff, mem_beamCone_itin_iff]
        refine Or.inr (Or.inr (Or.inr ⟨τ, ?_, rfl⟩))
        rw [List.length_nil, List.nil_append, prefixOf_succ, prefixOf_zero, List.nil_append]
      · rw [fMap_itinEquiv, fItin_inf, hτ_f]

private lemma mem_subDendriteEa_itin_iff {i : ℕ} {x : DInfty} :
    x ∈ subDendriteEa i ↔
      x = itinEquiv (.fin [] 0 ⟨dyadicSeq i, dyadicSeq_pos i, (dyadicSeq_lt_one i).le⟩) ∨
        (∃ s m r, x = itinEquiv (.fin ((0, i) :: s) m r)) ∨
        ∃ σ, σ 0 = (0, i) ∧ x = itinEquiv (.inf σ) := by
  rw [subDendriteEa_eq_starCone i, mem_preimage, mem_starCone_itin_iff, List.length_singleton]
  have hctr : itinEquiv (itinOfStarCenter [(0, i)]) =
      itinEquiv (.fin [] 0 ⟨dyadicSeq i, dyadicSeq_pos i, (dyadicSeq_lt_one i).le⟩) := by
    rw [← List.nil_append [(0, i)], itinOfStarCenter_append_singleton]
  rw [hctr]
  constructor
  · rintro (rfl | ⟨s, m, r, rfl⟩ | ⟨σ, hσ, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨s, m, r, rfl⟩)
    · have h0 : σ 0 = (0, i) := by
        have hp := congrArg (fun l : List (ℕ × ℕ) ↦ l.head?) hσ
        simp only [prefixOf_succ, prefixOf_zero, List.nil_append, List.head?_cons,
          Option.some.injEq] at hp
        exact hp
      exact Or.inr (Or.inr ⟨σ, h0, rfl⟩)
  · rintro (rfl | ⟨s, m, r, rfl⟩ | ⟨σ, hσ, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨s, m, r, rfl⟩)
    · refine Or.inr (Or.inr ⟨σ, ?_, rfl⟩)
      rw [prefixOf_succ, prefixOf_zero, List.nil_append, hσ]

private lemma fMap_mem_iUnion_branchE_ge_of_Ea {i : ℕ} {x : DInfty} (hx : x ∈ subDendriteEa i) :
    fMap x ∈ ⋃ (n : ℕ), ⋃ (_ : dyadicExp i ≤ n), branchE n := by
  rcases mem_subDendriteEa_itin_iff.mp hx with rfl | ⟨s, m, r, rfl⟩ | ⟨σ, hσ, rfl⟩
  · rw [fMap_itinEquiv, fItin_fin_nil_zero, itinEquiv_origin_eq]
    exact mem_iUnion₂.mpr ⟨dyadicExp i, le_rfl, originPt_mem_branchE _⟩
  · cases s with
    | nil =>
      rw [fMap_itinEquiv, fItin_fin_singleton_zero]
      refine mem_iUnion₂.mpr ⟨m + dyadicExp i, Nat.le_add_left _ m, ?_⟩
      rw [mem_branchE_iff, mem_beamCone_itin_iff]
      exact Or.inr (Or.inl ⟨r, rfl⟩)
    | cons b tl =>
      rcases b with ⟨k, j⟩
      rw [fMap_itinEquiv, fItin_fin_cons_zero_cons]
      refine mem_iUnion₂.mpr ⟨k + dyadicExp i, Nat.le_add_left _ k, ?_⟩
      rw [mem_branchE_iff, mem_beamCone_itin_iff]
      exact Or.inr (Or.inr (Or.inl ⟨j, tl, m, r, rfl⟩))
  · have hσ0 : (σ 0).1 = 0 := congrArg Prod.fst hσ
    have hσ2 : (σ 0).2 = i := congrArg Prod.snd hσ
    rw [fMap_itinEquiv, fItin_inf]
    refine mem_iUnion₂.mpr ⟨(σ 1).1 + dyadicExp i, Nat.le_add_left _ _, ?_⟩
    rw [mem_branchE_iff, mem_beamCone_itin_iff]
    refine Or.inr (Or.inr (Or.inr ⟨fInfSeq σ, ?_, rfl⟩))
    rw [List.length_nil, List.nil_append, prefixOf_succ, prefixOf_zero, List.nil_append,
      fInfSeq_zero_of_zero hσ0, hσ2]

private lemma fMap_injOn_subDendriteEa (i : ℕ) : Set.InjOn fMap (subDendriteEa i) := by
  intro x₁ hx₁ x₂ hx₂ heq
  rcases mem_subDendriteEa_itin_iff.mp hx₁ with rfl | ⟨s₁, m₁, r₁, rfl⟩ | ⟨σ₁, hσ₁, rfl⟩ <;>
    rcases mem_subDendriteEa_itin_iff.mp hx₂ with rfl | ⟨s₂, m₂, r₂, rfl⟩ | ⟨σ₂, hσ₂, rfl⟩
  · rfl
  · exfalso
    rw [fMap_itinEquiv, fItin_fin_nil_zero, fMap_itinEquiv] at heq
    cases s₂ with
    | nil =>
      rw [fItin_fin_singleton_zero] at heq
      exact absurd (itinEquiv.injective heq) (by simp)
    | cons b₂ tl₂ =>
      rcases b₂ with ⟨k₂, j₂⟩
      rw [fItin_fin_cons_zero_cons] at heq
      exact absurd (itinEquiv.injective heq) (by simp)
  · exfalso
    rw [fMap_itinEquiv, fItin_fin_nil_zero, fMap_itinEquiv, fItin_inf] at heq
    exact absurd (itinEquiv.injective heq) (by simp)
  · exfalso
    rw [fMap_itinEquiv, fMap_itinEquiv, fItin_fin_nil_zero] at heq
    cases s₁ with
    | nil =>
      rw [fItin_fin_singleton_zero] at heq
      exact absurd (itinEquiv.injective heq) (by simp)
    | cons b₁ tl₁ =>
      rcases b₁ with ⟨k₁, j₁⟩
      rw [fItin_fin_cons_zero_cons] at heq
      exact absurd (itinEquiv.injective heq) (by simp)
  · rw [fMap_itinEquiv, fMap_itinEquiv] at heq
    cases s₁ with
    | nil =>
      cases s₂ with
      | nil =>
        rw [fItin_fin_singleton_zero, fItin_fin_singleton_zero] at heq
        have hinj := itinEquiv.injective heq
        simp only [DendriteItin.fin.injEq, true_and] at hinj
        have hm : m₁ = m₂ := by omega
        subst hm
        rw [hinj.2]
      | cons b₂ tl₂ =>
        rcases b₂ with ⟨k₂, j₂⟩
        rw [fItin_fin_singleton_zero, fItin_fin_cons_zero_cons] at heq
        exact absurd (itinEquiv.injective heq) (by simp)
    | cons b₁ tl₁ =>
      rcases b₁ with ⟨k₁, j₁⟩
      cases s₂ with
      | nil =>
        rw [fItin_fin_cons_zero_cons, fItin_fin_singleton_zero] at heq
        exact absurd (itinEquiv.injective heq) (by simp)
      | cons b₂ tl₂ =>
        rcases b₂ with ⟨k₂, j₂⟩
        rw [fItin_fin_cons_zero_cons, fItin_fin_cons_zero_cons] at heq
        have hinj := itinEquiv.injective heq
        simp only [DendriteItin.fin.injEq, List.cons.injEq, Prod.mk.injEq] at hinj
        have hk : k₁ = k₂ := by omega
        subst hk
        rw [hinj.1.1.2, hinj.1.2, hinj.2.1, hinj.2.2]
  · exfalso
    rw [fMap_itinEquiv, fMap_itinEquiv, fItin_inf] at heq
    cases s₁ with
    | nil =>
      rw [fItin_fin_singleton_zero] at heq
      exact absurd (itinEquiv.injective heq) (by simp)
    | cons b₁ tl₁ =>
      rcases b₁ with ⟨k₁, j₁⟩
      rw [fItin_fin_cons_zero_cons] at heq
      exact absurd (itinEquiv.injective heq) (by simp)
  · exfalso
    rw [fMap_itinEquiv, fItin_inf, fMap_itinEquiv, fItin_fin_nil_zero] at heq
    exact absurd (itinEquiv.injective heq) (by simp)
  · exfalso
    rw [fMap_itinEquiv, fItin_inf, fMap_itinEquiv] at heq
    cases s₂ with
    | nil =>
      rw [fItin_fin_singleton_zero] at heq
      exact absurd (itinEquiv.injective heq) (by simp)
    | cons b₂ tl₂ =>
      rcases b₂ with ⟨k₂, j₂⟩
      rw [fItin_fin_cons_zero_cons] at heq
      exact absurd (itinEquiv.injective heq) (by simp)
  · rw [fMap_itinEquiv, fItin_inf, fMap_itinEquiv, fItin_inf] at heq
    have hinj := itinEquiv.injective heq
    simp only [DendriteItin.inf.injEq] at hinj
    have h0₁ : (σ₁ 0).1 = 0 := congrArg Prod.fst hσ₁
    have h0₂ : (σ₂ 0).1 = 0 := congrArg Prod.fst hσ₂
    have hσ_eq : σ₁ = σ₂ := by
      funext t
      rcases t with _ | _ | t'
      · exact hσ₁.trans hσ₂.symm
      · change σ₁ 1 = σ₂ 1
        have h0 := congrFun hinj 0
        rw [fInfSeq_zero_of_zero h0₁, fInfSeq_zero_of_zero h0₂] at h0
        simp only [Prod.mk.injEq] at h0
        have h0₁_snd : (σ₁ 0).2 = i := congrArg Prod.snd hσ₁
        have h0₂_snd : (σ₂ 0).2 = i := congrArg Prod.snd hσ₂
        rw [h0₁_snd, h0₂_snd] at h0
        exact Prod.ext (by omega) h0.2
      · have ht := congrFun hinj (t' + 1)
        rwa [fInfSeq_succ_of_zero h0₁, fInfSeq_succ_of_zero h0₂] at ht
    rw [hσ_eq]

lemma fMap_image_subDendriteEa_eq (i : ℕ) :
    fMap '' subDendriteEa i = ⋃ (n : ℕ), ⋃ (_ : dyadicExp i ≤ n), branchE n := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact fMap_mem_iUnion_branchE_ge_of_Ea hx
  · intro y hy
    obtain ⟨n, hn, hyn⟩ := mem_iUnion₂.mp hy
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm (dyadicExp i) k] at hyn
    rw [mem_branchE_iff, mem_beamCone_itin_iff] at hyn
    rcases hyn with rfl | ⟨r, rfl⟩ | ⟨j, tl, m, r, rfl⟩ | ⟨σ, hσ, rfl⟩
    · rw [itinOfStarCenter_nil, itinEquiv_origin_eq]
      refine ⟨itinEquiv (.fin [] 0 ⟨dyadicSeq i, dyadicSeq_pos i, (dyadicSeq_lt_one i).le⟩),
        mem_subDendriteEa_itin_iff.mpr (Or.inl rfl), ?_⟩
      rw [fMap_itinEquiv, fItin_fin_nil_zero, itinEquiv_origin_eq]
    · refine ⟨itinEquiv (.fin [(0, i)] k r),
        mem_subDendriteEa_itin_iff.mpr (Or.inr (Or.inl ⟨[], k, r, rfl⟩)), ?_⟩
      rw [fMap_itinEquiv, fItin_fin_singleton_zero]
    · simp only [List.nil_append]
      refine ⟨itinEquiv (.fin ((0, i) :: (k, j) :: tl) m r),
        mem_subDendriteEa_itin_iff.mpr (Or.inr (Or.inl ⟨(k, j) :: tl, m, r, rfl⟩)), ?_⟩
      rw [fMap_itinEquiv, fItin_fin_cons_zero_cons]
    · have hσ0 : (σ 0).1 = k + dyadicExp i := by
        have hp := congrArg (fun l : List (ℕ × ℕ) ↦ l.head?) hσ
        simp only [List.length_nil, Nat.zero_add, prefixOf_succ, prefixOf_zero, List.nil_append,
          List.head?_cons, Option.some.injEq] at hp
        exact congrArg Prod.fst hp
      let τ : ℕ → ℕ × ℕ := fun t ↦
        match t with
        | 0 => (0, i)
        | 1 => (k, (σ 0).2)
        | t' + 2 => σ (t' + 1)
      have hτ_f : fInfSeq τ = σ := by
        funext t
        cases t with
        | zero =>
          rw [fInfSeq_zero_of_zero rfl]
          exact Prod.ext hσ0.symm rfl
        | succ t' =>
          rw [fInfSeq_succ_of_zero rfl]
      refine ⟨itinEquiv (.inf τ),
        mem_subDendriteEa_itin_iff.mpr (Or.inr (Or.inr ⟨τ, rfl, rfl⟩)), ?_⟩
      rw [fMap_itinEquiv, fItin_inf, hτ_f]

/-- **Remark 4.2(v)** (`main.tex:484-488`): for every $i \in \mathbb{N}$, the subdendrite
$E_{a_i}$ (`subDendriteEa i`) is homeomorphic to $D_\infty$. -/
noncomputable def subDendriteEa_homeomorph (i : ℕ) : subDendriteEa i ≃ₜ DInfty := by
  let B : Set DInfty := ⋃ (n : ℕ), ⋃ (_ : dyadicExp i ≤ n), branchE n
  have hEa_comp : IsCompact (subDendriteEa i) := by
    rw [subDendriteEa_eq_starCone i]
    exact ((starCone_isClosed _).preimage continuous_subtype_val).isCompact
  have : CompactSpace (subDendriteEa i) := isCompact_iff_compactSpace.mp hEa_comp
  let fEa : subDendriteEa i → B := fun x ↦ ⟨fMap x.1, fMap_mem_iUnion_branchE_ge_of_Ea x.2⟩
  have hfEa_cont : Continuous fEa := (continuous_fMap.comp continuous_subtype_val).subtype_mk _
  have hfEa_bij : Function.Bijective fEa := by
    constructor
    · intro x₁ x₂ heq
      exact Subtype.ext (fMap_injOn_subDendriteEa i x₁.2 x₂.2 (congrArg Subtype.val heq))
    · intro y
      have hy_img : y.1 ∈ fMap '' subDendriteEa i := (fMap_image_subDendriteEa_eq i).symm ▸ y.2
      obtain ⟨x, hx, hfx⟩ := hy_img
      exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩
  let e₁ : subDendriteEa i ≃ₜ B :=
    (Equiv.ofBijective fEa hfEa_bij).toHomeomorphOfContinuousClosed
      hfEa_cont hfEa_cont.isClosedMap
  exact e₁.trans (iUnion_branchE_ge_homeomorph (dyadicExp i))

end Remark42Properties

end Papers.arxiv_2502_02778
