module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongjin Wu, Ulrik Brandes, "Global
   synchronization beyond dense graphs: the case of threshold graphs", arXiv:2511.12646,
   https://arxiv.org/abs/2511.12646. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12646.VectorGeometry

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Synchronization Primitives for Homogeneous Kuramoto Networks

This module formalizes Section 5 of Wu–Brandes (`arXiv:2511.12646`,
`05_local_sync_primitives.tex`), establishing the local geometric and graph-theoretic
synchronization primitives that drive the threshold-graph induction:

1. **Fundamental Geometric Trichotomy and Stable Twin Synchronization**:
   - `false_twins` and `IsGeomClosedTwins.cases`: exact three-case classification of unit vectors
     `v_a, v_b ∈ S¹` satisfying `v_b + q = μ_a v_a` and `v_a + q = μ_b v_b`.
   - `sync_twins`, `IsGeomStableClosedTwins.phasor_eq`, and `IsGeomStableClosedTwins.angle_eq`:
     nonnegativity `μ_a, μ_b ≥ 0` forces `v_a = v_b`.
2. **Phasor Geometry of Closed Twins and Windmill Synchronization**:
   - `IsClosedTwins.isGeomStableClosedTwins`, `cor_twins_sync`, and `cor_twins_sync_angle`:
     closed twins at any second-order stationary point form geometrically stable closed twins and
     therefore synchronize.
   - `isSecondOrderGloballySynchronizing_windmillGraph`: every windmill graph `W_{p, m}` is
     second-order globally synchronizing, proved via closed-twin synchronization on each blade and
     evaluation of the Hessian quadratic form on blade indicator vectors.
3. **Synchronous Pendant Extension**:
   - `sync_implies_common_alignment`: if `Q ⊔ S` is synchronized at a second-order stationary point
     with `N(i) ⊆ S` on `Q` and `N(i) = P ⊔ N_Q(i) ⊔ (S \ {i})` on nonempty `S`, then the phasor
     sum over `P` is either zero or positively collinear with the common phasor of `Q ⊔ S`.
   - `pendant_sync`: synchronous pendant substructures `Q` attached only to `S₁` propagate
     synchronization across the full clique `S₁ ⊔ S₂`.

## Main declarations

- `Papers.arxiv_2511_12646.false_twins`,
  `Papers.arxiv_2511_12646.IsGeomClosedTwins.cases`,
  `Papers.arxiv_2511_12646.sync_twins`,
  `Papers.arxiv_2511_12646.IsGeomStableClosedTwins.phasor_eq`,
  `Papers.arxiv_2511_12646.IsGeomStableClosedTwins.angle_eq`.
- `Papers.arxiv_2511_12646.IsClosedTwins.isGeomStableClosedTwins`,
  `Papers.arxiv_2511_12646.cor_twins_sync`,
  `Papers.arxiv_2511_12646.cor_twins_sync_angle`,
  `Papers.arxiv_2511_12646.isSecondOrderGloballySynchronizing_windmillGraph`.
- `Papers.arxiv_2511_12646.sync_implies_common_alignment`,
  `Papers.arxiv_2511_12646.pendant_sync`.

## Source correspondence

- `05_local_sync_primitives.tex`: Lemma `\label{false-twins}` (`05_local_sync_primitives.tex:6-42`),
  Corollary `\label{sync_twins}` (`05_local_sync_primitives.tex:62-67`), Corollary
  `\label{cor:twins-sync}` (`05_local_sync_primitives.tex:116-144`), Windmill Theorem
  (`05_local_sync_primitives.tex:160-199`, second-order part; global synchronization completed in
  the main theorem module), Definition `\label{def:geometric_twins}` consequence
  (`05_local_sync_primitives.tex:203-217`), Lemma `\label{lem:sync-implies-common-alignment}`
  (`05_local_sync_primitives.tex:224-285`), and Lemma `\label{lemma:pendant}`
  (`05_local_sync_primitives.tex:294-350`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2511_12646

/-! ### Fundamental Geometric Trichotomy and Stable Twin Synchronization -/

section GeometricTwins

/-- Lemma `\label{false-twins}` (`05_local_sync_primitives.tex:6-22`): if two unit vectors
`va, vb ∈ ℝ²` satisfy `vb + q = μa • va` and `va + q = μb • vb`, then either
(1) `va = vb` and `μa = μb`,
(2) `va = -vb`, `μa + μb = -2`, and `(μa, μb) ≠ (-1, -1)`, or
(3) `μa = -1`, `μb = -1`, and `va + vb + q = 0`. -/
theorem false_twins {va vb q : EuclideanSpace ℝ (Fin 2)} {μa μb : ℝ}
    (hva : ‖va‖ = 1) (hvb : ‖vb‖ = 1)
    (ha : vb + q = μa • va) (hb : va + q = μb • vb) :
    (va = vb ∧ μa = μb) ∨
      (va = -vb ∧ μa + μb = -2 ∧ (μa, μb) ≠ (-1, -1)) ∨
      (μa = -1 ∧ μb = -1 ∧ va + vb + q = 0) := by
  have hlin : (μa + 1) • va = (μb + 1) • vb := by
    calc
      (μa + 1) • va = μa • va + va := by rw [add_smul, one_smul]
      _ = (vb + q) + va := by rw [← ha]
      _ = (va + q) + vb := by abel
      _ = μb • vb + vb := by rw [hb]
      _ = (μb + 1) • vb := by rw [add_smul, one_smul]
  have hnorm : |μa + 1| = |μb + 1| := by
    have h := congrArg norm hlin
    simpa [norm_smul, Real.norm_eq_abs, hva, hvb] using h
  by_cases hμa : μa = -1
  · right; right
    have hμb : μb = -1 := by
      rw [hμa] at hnorm
      norm_num at hnorm
      linarith [abs_eq_zero.mp hnorm.symm]
    refine ⟨hμa, hμb, ?_⟩
    calc
      va + vb + q = vb + (va + q) := by abel
      _ = vb + (-1 : ℝ) • vb := by rw [hb, hμb]
      _ = 0 := by simp
  · have hnz : μa + 1 ≠ 0 := fun h ↦ hμa (by linarith)
    rcases abs_eq_abs.mp hnorm with heq | hneg
    · left
      have hμ : μa = μb := by linarith
      subst hμ
      exact ⟨(smul_right_inj hnz).mp hlin, rfl⟩
    · right; left
      have hsum : μa + μb = -2 := by linarith
      have hsub : μb + 1 = -(μa + 1) := by linarith
      have hvec : (μa + 1) • va = (μa + 1) • (-vb) := by
        rw [hlin, hsub, neg_smul, smul_neg]
      exact ⟨(smul_right_inj hnz).mp hvec, hsum, fun hp ↦ hμa (Prod.mk.inj hp).1⟩

/-- Specialization of Lemma `\label{false-twins}` to `IsGeomClosedTwins θ a b`
(`05_local_sync_primitives.tex:203-212`). -/
theorem IsGeomClosedTwins.cases {V : Type*} {θ : EuclideanSpace ℝ V} {a b : V}
    (h : IsGeomClosedTwins θ a b) :
    ∃ (q : EuclideanSpace ℝ (Fin 2)) (μa μb : ℝ),
      phasor (θ b) + q = μa • phasor (θ a) ∧
      phasor (θ a) + q = μb • phasor (θ b) ∧
      ((phasor (θ a) = phasor (θ b) ∧ μa = μb) ∨
        (phasor (θ a) = -phasor (θ b) ∧ μa + μb = -2 ∧ (μa, μb) ≠ (-1, -1)) ∨
        (μa = -1 ∧ μb = -1 ∧ phasor (θ a) + phasor (θ b) + q = 0)) := by
  rw [isGeomClosedTwins_def] at h
  rcases h with ⟨q, μa, μb, ha, hb⟩
  exact ⟨q, μa, μb, ha, hb, false_twins (norm_phasor _) (norm_phasor _) ha hb⟩

/-- Corollary `\label{sync_twins}` (`05_local_sync_primitives.tex:62-67`): under the hypotheses of
`false_twins`, if in addition `0 ≤ μa` and `0 ≤ μb`, then `va = vb`. -/
theorem sync_twins {va vb q : EuclideanSpace ℝ (Fin 2)} {μa μb : ℝ}
    (hva : ‖va‖ = 1) (hvb : ‖vb‖ = 1) (hμa : 0 ≤ μa) (hμb : 0 ≤ μb)
    (ha : vb + q = μa • va) (hb : va + q = μb • vb) :
    va = vb := by
  rcases false_twins hva hvb ha hb with ⟨heq, _⟩ | ⟨_, hsum, _⟩ | ⟨h1, _, _⟩
  · exact heq
  · linarith
  · linarith

/-- Geometrically stable closed twins have identical unit phasors
(`05_local_sync_primitives.tex:203-217`). -/
theorem IsGeomStableClosedTwins.phasor_eq {V : Type*} {θ : EuclideanSpace ℝ V} {a b : V}
    (h : IsGeomStableClosedTwins θ a b) :
    phasor (θ a) = phasor (θ b) := by
  rcases (isGeomStableClosedTwins_iff).mp h with ⟨q, μa, μb, hμa, hμb, ha, hb⟩
  exact sync_twins (norm_phasor _) (norm_phasor _) hμa hμb ha hb

/-- Geometrically stable closed twins have equal phases modulo `2 * π`. -/
theorem IsGeomStableClosedTwins.angle_eq {V : Type*} {θ : EuclideanSpace ℝ V} {a b : V}
    (h : IsGeomStableClosedTwins θ a b) :
    (θ a : Real.Angle) = (θ b : Real.Angle) :=
  phasor_eq_iff_angle_eq.mp h.phasor_eq

end GeometricTwins

/-! ### Closed Twins and Windmill Graph Synchronization -/

section ClosedTwinsAndWindmill

/-- Graph-theoretic closed twins at any second-order stationary point form geometrically stable
closed twins (`05_local_sync_primitives.tex:121-144` and `216`). -/
theorem IsClosedTwins.isGeomStableClosedTwins {V : Type*} [Fintype V] {G : SimpleGraph V}
    {θ : EuclideanSpace ℝ V} {a b : V} (hab : IsClosedTwins G a b) (hθ : IsSOSP G θ) :
    IsGeomStableClosedTwins θ a b := by
  classical
  rw [isGeomStableClosedTwins_iff]
  by_cases hne : a = b
  · subst hne
    exact ⟨-phasor (θ a), 0, 0, le_rfl, le_rfl, by simp, by simp⟩
  · obtain ⟨hadj, hsdiff⟩ := (isClosedTwins_iff_adj_and_sdiff hne).mp hab
    let M : Finset V := (G.neighborFinset a).erase b
    have hMb : (G.neighborFinset b).erase a = M := by
      ext k
      have hk := Set.ext_iff.mp hsdiff k
      simpa [M, Finset.mem_erase, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborSet,
        and_comm] using hk.symm
    have hsum_a : ∑ j ∈ G.neighborFinset a, phasor (θ j) =
        phasor (θ b) + ∑ j ∈ M, phasor (θ j) := by
      rw [← Finset.add_sum_erase _ _ ((G.mem_neighborFinset a b).mpr hadj)]
    have hsum_b : ∑ j ∈ G.neighborFinset b, phasor (θ j) =
        phasor (θ a) + ∑ j ∈ M, phasor (θ j) := by
      rw [← Finset.add_sum_erase _ _ ((G.mem_neighborFinset b a).mpr hadj.symm), hMb]
    obtain ⟨μa, hμa, ha_eq⟩ := stable_eq hθ a
    obtain ⟨μb, hμb, hb_eq⟩ := stable_eq hθ b
    rw [hsum_a] at ha_eq
    rw [hsum_b] at hb_eq
    exact ⟨∑ j ∈ M, phasor (θ j), μa, μb, hμa, hμb, ha_eq, hb_eq⟩

/-- Corollary `\label{cor:twins-sync}` (`05_local_sync_primitives.tex:116-119`): closed twins have
equal phasors at every second-order stationary point of `kuramotoEnergy G`. -/
theorem cor_twins_sync {V : Type*} [Fintype V] {G : SimpleGraph V} {θ : EuclideanSpace ℝ V}
    (hθ : IsSOSP G θ) {a b : V} (hab : IsClosedTwins G a b) :
    phasor (θ a) = phasor (θ b) :=
  (hab.isGeomStableClosedTwins hθ).phasor_eq

/-- Angle-modulo-`2π` form of Corollary `\label{cor:twins-sync}`. -/
theorem cor_twins_sync_angle {V : Type*} [Fintype V] {G : SimpleGraph V}
    {θ : EuclideanSpace ℝ V} (hθ : IsSOSP G θ) {a b : V} (hab : IsClosedTwins G a b) :
    (θ a : Real.Angle) = (θ b : Real.Angle) :=
  phasor_eq_iff_angle_eq.mp (cor_twins_sync hθ hab)

private lemma isClosedTwins_windmillGraph_blade (p m : ℕ) (l : Fin m) (j₁ j₂ : Fin (p - 1)) :
    IsClosedTwins (windmillGraph p m) (some (l, j₁)) (some (l, j₂)) := by
  rw [isClosedTwins_iff]
  ext u
  cases u with
  | none => simp
  | some x =>
    rcases x with ⟨l', k⟩
    simp only [Set.mem_insert_iff, Option.some.injEq, Prod.mk.injEq, SimpleGraph.mem_neighborSet,
      windmillGraph_adj_some_some]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, _⟩)
      · exact by_cases (fun h : k = j₂ ↦ .inl ⟨rfl, h⟩) (fun h ↦ .inr ⟨rfl, Ne.symm h⟩)
      · exact by_cases (fun h : k = j₂ ↦ .inl ⟨rfl, h⟩) (fun h ↦ .inr ⟨rfl, Ne.symm h⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, _⟩)
      · exact by_cases (fun h : k = j₁ ↦ .inl ⟨rfl, h⟩) (fun h ↦ .inr ⟨rfl, Ne.symm h⟩)
      · exact by_cases (fun h : k = j₁ ↦ .inl ⟨rfl, h⟩) (fun h ↦ .inr ⟨rfl, Ne.symm h⟩)

private def bladeEmbed (p m : ℕ) (l : Fin m) : Fin (p - 1) ↪ Option (Fin m × Fin (p - 1)) where
  toFun j := some (l, j)
  inj' _ _ h := (Prod.mk.inj (Option.some.inj h)).2

private lemma bladeEmbed_apply (p m : ℕ) (l : Fin m) (j : Fin (p - 1)) :
    bladeEmbed p m l j = some (l, j) :=
  rfl

private lemma neighborFinset_windmillGraph_some (p m : ℕ) (l : Fin m) (j₀ : Fin (p - 1)) :
    (windmillGraph p m).neighborFinset (some (l, j₀)) =
      insert none ((Finset.univ.erase j₀).map (bladeEmbed p m l)) := by
  ext u
  cases u with
  | none => simp
  | some x =>
    rcases x with ⟨l', j⟩
    simp only [SimpleGraph.mem_neighborFinset, windmillGraph_adj_some_some, Finset.mem_insert,
      reduceCtorEq, false_or, Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
      bladeEmbed_apply]
    constructor
    · rintro ⟨rfl, hne⟩; exact ⟨j, hne.symm, rfl⟩
    · rintro ⟨k, hk, h⟩
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
      exact ⟨rfl, hk.symm⟩

private lemma windmillGraph_hessian_blade_indicator {p m : ℕ}
    {θ : EuclideanSpace ℝ (Option (Fin m × Fin (p - 1)))} (l : Fin m)
    (hanti : ∀ j : Fin (p - 1), Real.cos (θ (some (l, j)) - θ none) = -1) :
    let x : EuclideanSpace ℝ (Option (Fin m × Fin (p - 1))) :=
      WithLp.toLp 2 fun u ↦ match u with
        | none => 0
        | some (l', _) => if l' = l then 1 else 0
    inner ℝ (TauCeti.hessianOperator (kuramotoEnergy (windmillGraph p m)) θ x) x =
      -((p - 1 : ℕ) : ℝ) := by
  intro x
  rw [inner_hessianOperator_kuramotoEnergy]
  let term := fun u v : Option (Fin m × Fin (p - 1)) ↦
    (windmillGraph p m).adjMatrix ℝ u v * Real.cos (θ u - θ v) * (x u - x v) ^ 2
  have hpoint : ∀ u v, term u v =
      (match u, v with
        | none, some (l', _) => if l' = l then (-1 : ℝ) else 0
        | some (l', _), none => if l' = l then (-1 : ℝ) else 0
        | _, _ => 0) := by
    intro u v
    rcases u with _ | ⟨l₁, j₁⟩ <;> rcases v with _ | ⟨l₂, j₂⟩
    · simp [term, x]
    · by_cases hl : l₂ = l
      · subst hl
        have hcos : Real.cos (θ none - θ (some (l₂, j₂))) = -1 := by
          rw [← Real.cos_neg, neg_sub]; exact hanti j₂
        simp [term, x, SimpleGraph.adjMatrix_apply, hcos]
      · simp [term, x, hl]
    · by_cases hl : l₁ = l
      · subst hl
        simp [term, x, SimpleGraph.adjMatrix_apply, hanti j₁]
      · simp [term, x, hl]
    · by_cases hadj : (windmillGraph p m).Adj (some (l₁, j₁)) (some (l₂, j₂))
      · obtain ⟨rfl, _⟩ := (windmillGraph_adj_some_some p m l₁ l₂ j₁ j₂).mp hadj
        simp [term, x]
      · simp [term, SimpleGraph.adjMatrix_apply, hadj]
  change (1 / 2 : ℝ) * ∑ u, ∑ v, term u v = -((p - 1 : ℕ) : ℝ)
  simp_rw [hpoint]
  simp only [Fintype.sum_option, zero_add, Fintype.sum_prod_type, Finset.sum_const_zero, add_zero]
  have hsum_blade : (∑ l' : Fin m, ∑ _j : Fin (p - 1), if l' = l then (-1 : ℝ) else 0) =
      -((p - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_eq_single l
      (fun l' _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne)
      (fun hl ↦ absurd (Finset.mem_univ l) hl)]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_blade]
  ring

/-- Windmill synchronization theorem (`05_local_sync_primitives.tex:160-199`, second-order global
synchronization part): every windmill graph `windmillGraph p m` is second-order globally
synchronizing. -/
theorem isSecondOrderGloballySynchronizing_windmillGraph (p m : ℕ) :
    IsSecondOrderGloballySynchronizing (windmillGraph p m) := by
  rw [isSecondOrderGloballySynchronizing_iff]
  intro θ hθ
  rw [isFullySynchronized_iff_phasor_eq]
  suffices hnone : ∀ u : Option (Fin m × Fin (p - 1)), phasor (θ u) = phasor (θ none) by
    intro u v; rw [hnone u, hnone v]
  intro u
  cases u with
  | none => rfl
  | some x =>
    rcases x with ⟨l, j₀⟩
    have hblade : ∀ j : Fin (p - 1),
        phasor (θ (some (l, j))) = phasor (θ (some (l, j₀))) :=
      fun j ↦ cor_twins_sync hθ (isClosedTwins_windmillGraph_blade p m l j j₀)
    obtain ⟨μ, _, hμ_eq⟩ := stable_eq hθ (some (l, j₀))
    rw [neighborFinset_windmillGraph_some, Finset.sum_insert (by simp [bladeEmbed_apply]),
      Finset.sum_map] at hμ_eq
    simp only [bladeEmbed_apply] at hμ_eq
    have hsum_rest : (∑ j ∈ Finset.univ.erase j₀,
        phasor (θ (some (l, j)))) = (((p - 1) - 1 : ℕ) : ℝ) • phasor (θ (some (l, j₀))) := by
      rw [Finset.sum_congr rfl fun j _ ↦ hblade j, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
      ext k; simp [nsmul_eq_mul]
    rw [hsum_rest] at hμ_eq
    let c : ℝ := μ - (((p - 1) - 1 : ℕ) : ℝ)
    have hvc : phasor (θ none) = c • phasor (θ (some (l, j₀))) := by
      dsimp [c]; rw [sub_smul, ← hμ_eq]; abel
    have habs : |c| = 1 := by
      have hn := congrArg norm hvc
      simpa [norm_smul, Real.norm_eq_abs, norm_phasor] using hn.symm
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with hc1 | hc_neg1
    · rw [hvc, hc1, one_smul]
    · exfalso
      have hanti : ∀ j : Fin (p - 1), Real.cos (θ (some (l, j)) - θ none) = -1 := fun j ↦ by
        rw [← inner_phasor_eq_cos, hblade j, hvc, hc_neg1, neg_one_smul, inner_neg_right,
          real_inner_self_eq_norm_sq, norm_phasor]
        norm_num
      have hquad := windmillGraph_hessian_blade_indicator l hanti
      have hpsd := ((isSOSP_iff _).mp hθ).2
        (WithLp.toLp 2 fun u ↦ match u with
          | none => 0
          | some (l', _) => if l' = l then 1 else 0)
      have hpos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Fin.pos j₀)
      linarith

end ClosedTwinsAndWindmill

/-! ### Synchronous Pendant Extension -/

section SynchronousPendant

/-- Lemma `\label{lem:sync-implies-common-alignment}` (`05_local_sync_primitives.tex:224-285`):
let `Q, S, P` be pairwise disjoint vertex finsets with `S` nonempty, `N(i) ⊆ S` for all `i ∈ Q`,
and `N(i) = P ∪ (N(i) ∩ Q) ∪ (S \ {i})` for all `i ∈ S`. If `θ` is a second-order stationary point
of `kuramotoEnergy G` at which `Q ∪ S` shares a common phasor `v`, then `∑ j ∈ P, phasor (θ j)` is
either positively collinear with `v` or equal to `0`. -/
theorem sync_implies_common_alignment {V : Type*} [Fintype V] {G : SimpleGraph V}
    {Q S P : Finset V} (hQS : Disjoint Q S) (hQP : Disjoint Q P) (hSP : Disjoint S P)
    (hS : S.Nonempty) (hQ_sub : ∀ i ∈ Q, G.neighborSet i ⊆ (S : Set V))
    (hS_nbhd : ∀ i ∈ S,
      G.neighborSet i = (P : Set V) ∪ (G.neighborSet i ∩ (Q : Set V)) ∪ ((S : Set V) \ {i}))
    {θ : EuclideanSpace ℝ V} (hθ : IsSOSP G θ) {v : EuclideanSpace ℝ (Fin 2)}
    (hsync : ∀ i ∈ (Q : Set V) ∪ (S : Set V), phasor (θ i) = v) :
    PosCollinear (∑ j ∈ P, phasor (θ j)) v ∨ ∑ j ∈ P, phasor (θ j) = 0 := by
  classical
  rcases hS with ⟨i₀, hi₀⟩
  have hvi₀ : phasor (θ i₀) = v := hsync i₀ (Set.mem_union_right _ hi₀)
  have hv_norm : ‖v‖ = 1 := hvi₀ ▸ norm_phasor (θ i₀)
  have hv_ne : v ≠ 0 := hvi₀ ▸ phasor_ne_zero (θ i₀)
  let NQ₀ : Finset V := Q.filter fun q ↦ G.Adj i₀ q
  have hnbhd₀ : G.neighborFinset i₀ = P ∪ NQ₀ ∪ S.erase i₀ := by
    ext j
    have hj := Set.ext_iff.mp (hS_nbhd i₀ hi₀) j
    simpa [NQ₀, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborSet, Finset.mem_union,
      Finset.mem_filter, Finset.mem_erase, and_comm, or_assoc] using hj
  have hd_PNQ : Disjoint P NQ₀ :=
    Finset.disjoint_of_subset_right (Finset.filter_subset _ Q) hQP.symm
  have hd_PS : Disjoint P (S.erase i₀) :=
    Finset.disjoint_of_subset_right (Finset.erase_subset i₀ S) hSP.symm
  have hd_NQS : Disjoint NQ₀ (S.erase i₀) :=
    Finset.disjoint_of_subset_left (Finset.filter_subset _ Q)
      (Finset.disjoint_of_subset_right (Finset.erase_subset i₀ S) hQS)
  obtain ⟨μ₀, _, hμ₀_eq⟩ := stable_eq hθ i₀
  rw [hnbhd₀, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd_PS, hd_NQS⟩),
    Finset.sum_union hd_PNQ, hvi₀] at hμ₀_eq
  have hsum_NQ : ∑ j ∈ NQ₀, phasor (θ j) = (NQ₀.card : ℝ) • v := by
    rw [Finset.sum_congr rfl fun j hj ↦
      hsync j (Set.mem_union_left _ (Finset.mem_filter.mp hj).1), Finset.sum_const]
    ext k; dsimp only [NQ₀]; simp [nsmul_eq_mul]
  have hsum_Se : ∑ j ∈ S.erase i₀, phasor (θ j) = ((S.erase i₀).card : ℝ) • v := by
    rw [Finset.sum_congr rfl fun j hj ↦
      hsync j (Set.mem_union_right _ (Finset.mem_of_mem_erase hj)), Finset.sum_const]
    ext k; simp [nsmul_eq_mul]
  rw [hsum_NQ, hsum_Se] at hμ₀_eq
  let c : ℝ := μ₀ - (NQ₀.card : ℝ) - ((S.erase i₀).card : ℝ)
  have hsumP : ∑ j ∈ P, phasor (θ j) = c • v := by
    dsimp [c]; rw [sub_smul, sub_smul, ← hμ₀_eq]; abel
  rcases lt_trichotomy c 0 with hc_neg | hc0 | hc_pos
  · exfalso
    let QS : Finset V := Q ∪ S
    let x : EuclideanSpace ℝ V := WithLp.toLp 2 fun u ↦ if u ∈ QS then 1 else 0
    have hcut : ∀ a b : V, a ∈ QS → b ∉ QS → G.Adj a b → a ∈ S ∧ b ∈ P := by
      intro a b ha hb hadj
      rcases Finset.mem_union.mp ha with haQ | haS
      · exfalso
        exact hb (Finset.mem_union_right _ (hQ_sub a haQ hadj))
      · refine ⟨haS, ?_⟩
        have hb_mem : b ∈ G.neighborSet a := hadj
        rw [hS_nbhd a haS] at hb_mem
        rcases hb_mem with (hbP | ⟨_, hbQ⟩) | ⟨hbS, _⟩
        · exact hbP
        · exact absurd (Finset.mem_union_left _ hbQ) hb
        · exact absurd (Finset.mem_union_right _ hbS) hb
    have hcut_rev : ∀ a b : V, a ∈ S → b ∈ P → a ∈ QS ∧ b ∉ QS ∧ G.Adj a b := by
      intro a b haS hbP
      refine ⟨Finset.mem_union_right _ haS, fun hbQS ↦ ?_, ?_⟩
      · rcases Finset.mem_union.mp hbQS with hbQ | hbS
        · exact Finset.disjoint_left.mp hQP hbQ hbP
        · exact Finset.disjoint_left.mp hSP hbS hbP
      · change b ∈ G.neighborSet a
        rw [hS_nbhd a haS]
        exact .inl (.inl hbP)
    have hpoint : ∀ a b : V,
        G.adjMatrix ℝ a b * Real.cos (θ a - θ b) * (x a - x b) ^ 2 =
          (if a ∈ S ∧ b ∈ P then Real.cos (θ a - θ b) else 0) +
          (if a ∈ P ∧ b ∈ S then Real.cos (θ a - θ b) else 0) := by
      intro a b
      by_cases h1 : a ∈ S ∧ b ∈ P
      · have h2 : ¬ (a ∈ P ∧ b ∈ S) := fun h ↦ Finset.disjoint_left.mp hSP h1.1 h.1
        obtain ⟨haQS, hbQS, hadj⟩ := hcut_rev a b h1.1 h1.2
        simp [x, h1, h2, haQS, hbQS, SimpleGraph.adjMatrix_apply, hadj]
      · by_cases h2 : a ∈ P ∧ b ∈ S
        · obtain ⟨hbQS, haQS, hadj⟩ := hcut_rev b a h2.2 h2.1
          simp [x, h1, h2, haQS, hbQS, SimpleGraph.adjMatrix_apply, hadj.symm]
        · simp only [h1, h2, ↓reduceIte, add_zero]
          by_cases hadj : G.Adj a b
          · by_cases haQS : a ∈ QS <;> by_cases hbQS : b ∈ QS
            · simp [x, haQS, hbQS]
            · exact absurd (hcut a b haQS hbQS hadj) h1
            · exact absurd (hcut b a hbQS haQS hadj.symm).symm h2
            · simp [x, haQS, hbQS]
          · simp [SimpleGraph.adjMatrix_apply, hadj]
    have hquad := inner_hessianOperator_kuramotoEnergy G θ x
    simp_rw [hpoint, Finset.sum_add_distrib] at hquad
    have hsum1 : (∑ a : V, ∑ b : V, if a ∈ S ∧ b ∈ P then Real.cos (θ a - θ b) else 0) =
        ∑ a ∈ S, ∑ b ∈ P, Real.cos (θ a - θ b) := by
      have hin : ∀ a : V, (∑ b : V, if a ∈ S ∧ b ∈ P then Real.cos (θ a - θ b) else 0) =
          if a ∈ S then ∑ b ∈ P, Real.cos (θ a - θ b) else 0 := fun a ↦ by
        by_cases ha : a ∈ S <;> simp [ha]
      simp_rw [hin, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hsum2 : (∑ a : V, ∑ b : V, if a ∈ P ∧ b ∈ S then Real.cos (θ a - θ b) else 0) =
        ∑ a ∈ S, ∑ b ∈ P, Real.cos (θ a - θ b) := by
      have hin : ∀ a : V, (∑ b : V, if a ∈ P ∧ b ∈ S then Real.cos (θ a - θ b) else 0) =
          if a ∈ P then ∑ b ∈ S, Real.cos (θ a - θ b) else 0 := fun a ↦ by
        by_cases ha : a ∈ P <;> simp [ha]
      simp_rw [hin, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Real.cos_neg, neg_sub]
    rw [hsum1, hsum2] at hquad
    have hinner_val : (∑ a ∈ S, ∑ b ∈ P, Real.cos (θ a - θ b)) = (S.card : ℝ) * c := by
      have hrow : ∀ a ∈ S, ∑ b ∈ P, Real.cos (θ a - θ b) = c := fun a haS ↦ by
        simp_rw [← inner_phasor_eq_cos, hsync a (Set.mem_union_right _ haS), ← inner_sum, hsumP,
          inner_smul_right, real_inner_self_eq_norm_sq, hv_norm]
        ring
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
    rw [hinner_val] at hquad
    have hpsd := ((isSOSP_iff G).mp hθ).2 x
    have hScard : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₀, hi₀⟩)
    have hneg_prod : (S.card : ℝ) * c < 0 := mul_neg_of_pos_of_neg hScard hc_neg
    linarith
  · right; simp [hsumP, hc0]
  · left; exact posCollinear_of_eq_smul_pos hv_ne hc_pos hsumP

/-- Lemma `\label{lemma:pendant}` (`05_local_sync_primitives.tex:294-350`, Synchronous Pendant
Extension): let `Q, S₁, S₂, P` be pairwise disjoint vertex finsets such that `N(i) ⊆ S₁` for all
`i ∈ Q` and `N(i) = P ∪ (N(i) ∩ Q) ∪ ((S₁ ∪ S₂) \ {i})` for all `i ∈ S₁ ∪ S₂`. If `θ` is a
second-order stationary point of `kuramotoEnergy G` at which `Q ∪ S₁` is synchronized, then
`S₁ ∪ S₂` is synchronized at `θ`. -/
theorem pendant_sync {V : Type*} [Fintype V] {G : SimpleGraph V}
    {Q S₁ S₂ P : Finset V}
    (hQS₁ : Disjoint Q S₁) (hQS₂ : Disjoint Q S₂) (hQP : Disjoint Q P)
    (hS₁S₂ : Disjoint S₁ S₂) (hS₁P : Disjoint S₁ P) (hS₂P : Disjoint S₂ P)
    (hQ_sub : ∀ i ∈ Q, G.neighborSet i ⊆ (S₁ : Set V))
    (hS_nbhd : ∀ i ∈ (S₁ : Set V) ∪ (S₂ : Set V),
      G.neighborSet i =
        (P : Set V) ∪ (G.neighborSet i ∩ (Q : Set V)) ∪
          (((S₁ : Set V) ∪ (S₂ : Set V)) \ {i}))
    {θ : EuclideanSpace ℝ V} (hθ : IsSOSP G θ)
    (hsync : ∀ a ∈ (Q : Set V) ∪ (S₁ : Set V), ∀ b ∈ (Q : Set V) ∪ (S₁ : Set V),
      phasor (θ a) = phasor (θ b)) :
    ∀ a ∈ (S₁ : Set V) ∪ (S₂ : Set V), ∀ b ∈ (S₁ : Set V) ∪ (S₂ : Set V),
      phasor (θ a) = phasor (θ b) := by
  classical
  have hS₂_noQ : ∀ b ∈ S₂, G.neighborSet b ∩ (Q : Set V) = ∅ := by
    intro b hb
    ext q
    simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Finset.mem_coe,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hadj hqQ
    exact Finset.disjoint_left.mp hS₁S₂ (hQ_sub q hqQ hadj.symm) hb
  by_cases hS₁ : S₁.Nonempty
  · by_cases hS₂ : S₂.Nonempty
    · rcases hS₁ with ⟨a₀, ha₀⟩
      let v := phasor (θ a₀)
      have hv_sync : ∀ i ∈ (Q : Set V) ∪ (S₁ : Set V), phasor (θ i) = v :=
        fun i hi ↦ hsync i hi a₀ (Set.mem_union_right _ ha₀)
      have hnbhd_S₁ : ∀ i ∈ S₁,
          G.neighborSet i =
            (((S₂ ∪ P : Finset V) : Set V)) ∪ (G.neighborSet i ∩ (Q : Set V)) ∪
              ((S₁ : Set V) \ {i}) := by
        intro i hi
        have hi_not_S₂ : i ∉ (S₂ : Set V) := Finset.disjoint_left.mp hS₁S₂ hi
        nth_rw 1 [hS_nbhd i (Set.mem_union_left _ hi)]
        rw [Finset.coe_union]
        ext z
        simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
        have hz_ne_i : z ∈ (S₂ : Set V) → z ≠ i := fun h hzi ↦ hi_not_S₂ (hzi ▸ h)
        tauto
      have halign := sync_implies_common_alignment hQS₁
        (Finset.disjoint_union_right.mpr ⟨hQS₂, hQP⟩)
        (Finset.disjoint_union_right.mpr ⟨hS₁S₂, hS₁P⟩)
        ⟨a₀, ha₀⟩ hQ_sub hnbhd_S₁ hθ hv_sync
      obtain ⟨μ, hμ_nn, hsum_S₂P⟩ :
          ∃ μ : ℝ, 0 ≤ μ ∧ ∑ k ∈ S₂ ∪ P, phasor (θ k) = μ • v := by
        rcases halign with hcol | hzero
        · rcases (posCollinear_iff).mp hcol with ⟨_, _, lam, hpos, hlam⟩
          exact ⟨lam, hpos.le, hlam⟩
        · exact ⟨0, le_rfl, by simp [hzero]⟩
      have hb_sync : ∀ b ∈ S₂, phasor (θ b) = v := by
        intro b hb
        let M : Finset V := S₁.erase a₀ ∪ S₂.erase b ∪ P
        let qVec : EuclideanSpace ℝ (Fin 2) := ∑ k ∈ M, phasor (θ k)
        have hd_12 : Disjoint (S₁.erase a₀) (S₂.erase b) :=
          hS₁S₂.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
        have hd_1P : Disjoint (S₁.erase a₀) P :=
          Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hS₁P
        have hd_2P : Disjoint (S₂.erase b) P :=
          Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hS₂P
        have h_eq1 : phasor (θ b) + qVec =
            (μ + ((S₁.erase a₀).card : ℝ)) • phasor (θ a₀) := by
          have hM_sum : qVec = (∑ k ∈ S₁.erase a₀, phasor (θ k)) +
              (∑ k ∈ S₂.erase b, phasor (θ k)) + ∑ k ∈ P, phasor (θ k) := by
            dsimp [qVec, M]
            rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd_1P, hd_2P⟩),
              Finset.sum_union hd_12]
          have hS₂P_split : ∑ k ∈ S₂ ∪ P, phasor (θ k) =
              phasor (θ b) + (∑ k ∈ S₂.erase b, phasor (θ k)) + ∑ k ∈ P, phasor (θ k) := by
            rw [Finset.sum_union hS₂P, ← Finset.add_sum_erase _ _ hb]
          have hS₁e_sum : ∑ k ∈ S₁.erase a₀, phasor (θ k) =
              ((S₁.erase a₀).card : ℝ) • v := by
            rw [Finset.sum_congr rfl fun k hk ↦
              hv_sync k (Set.mem_union_right _ (Finset.mem_of_mem_erase hk)), Finset.sum_const]
            ext idx; simp [nsmul_eq_mul]
          rw [hM_sum, hS₁e_sum]
          calc
            phasor (θ b) + (((S₁.erase a₀).card : ℝ) • v +
                ∑ k ∈ S₂.erase b, phasor (θ k) + ∑ k ∈ P, phasor (θ k)) =
                (phasor (θ b) + ∑ k ∈ S₂.erase b, phasor (θ k) + ∑ k ∈ P, phasor (θ k)) +
                  ((S₁.erase a₀).card : ℝ) • v := by abel
            _ = μ • v + ((S₁.erase a₀).card : ℝ) • v := by rw [← hS₂P_split, hsum_S₂P]
            _ = (μ + ((S₁.erase a₀).card : ℝ)) • phasor (θ a₀) := by rw [add_smul]
        have hnbhd_b : G.neighborFinset b = insert a₀ M := by
          ext z
          have hz := Set.ext_iff.mp (hS_nbhd b (Set.mem_union_right _ hb)) z
          rw [hS₂_noQ b hb, Set.union_empty] at hz
          have ha₀_ne_b : a₀ ≠ b := fun h ↦ Finset.disjoint_left.mp hS₁S₂ ha₀ (h ▸ hb)
          simp only [M, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_union,
            Finset.mem_erase]
          simp only [SimpleGraph.mem_neighborSet, Set.mem_union, Set.mem_sdiff,
            Set.mem_singleton_iff, Finset.mem_coe] at hz
          rw [hz]
          constructor
          · rintro (hzP | ⟨hzS₁ | hzS₂, hzb⟩)
            · exact .inr (.inr hzP)
            · exact by_cases (fun hza : z = a₀ ↦ .inl hza)
                (fun hza ↦ .inr (.inl (.inl ⟨hza, hzS₁⟩)))
            · exact .inr (.inl (.inr ⟨hzb, hzS₂⟩))
          · rintro (rfl | (⟨hza, hzS₁⟩ | ⟨hzb, hzS₂⟩) | hzP)
            · exact .inr ⟨.inl ha₀, ha₀_ne_b⟩
            · exact .inr ⟨.inl hzS₁, fun hzb ↦ Finset.disjoint_left.mp hS₁S₂ hzS₁ (hzb ▸ hb)⟩
            · exact .inr ⟨.inr hzS₂, hzb⟩
            · exact .inl hzP
        have ha₀_not_M : a₀ ∉ M := by
          simp only [M, Finset.mem_union, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
            false_or, not_or, not_and]
          exact ⟨fun _ hS₂a ↦ Finset.disjoint_left.mp hS₁S₂ ha₀ hS₂a,
            Finset.disjoint_left.mp hS₁P ha₀⟩
        obtain ⟨μb, hμb_nn, hb_eq⟩ := stable_eq hθ b
        rw [hnbhd_b, Finset.sum_insert ha₀_not_M] at hb_eq
        have htwins : IsGeomStableClosedTwins θ a₀ b :=
          (isGeomStableClosedTwins_iff).mpr
            ⟨qVec, μ + ((S₁.erase a₀).card : ℝ), μb, by positivity, hμb_nn, h_eq1, hb_eq⟩
        exact htwins.phasor_eq.symm
      have hall : ∀ x ∈ (S₁ : Set V) ∪ (S₂ : Set V), phasor (θ x) = v := by
        rintro x (hx1 | hx2)
        · exact hv_sync x (Set.mem_union_right _ hx1)
        · exact hb_sync x hx2
      intro a ha b hb
      rw [hall a ha, hall b hb]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS₂, Finset.coe_empty, Set.union_empty]
      intro a ha b hb
      exact hsync a (Set.mem_union_right _ ha) b (Set.mem_union_right _ hb)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS₁, Finset.coe_empty, Set.empty_union]
    intro a ha b hb
    refine cor_twins_sync hθ ?_
    rw [isClosedTwins_iff]
    have hclosed : ∀ c ∈ S₂, insert c (G.neighborSet c) = (P : Set V) ∪ (S₂ : Set V) := by
      intro c hc
      rw [hS_nbhd c (Set.mem_union_right _ hc), hS₂_noQ c hc,
        Finset.not_nonempty_iff_eq_empty.mp hS₁, Finset.coe_empty, Set.empty_union,
        Set.union_empty]
      ext z
      simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
        Finset.mem_coe]
      constructor
      · rintro (rfl | hzP | ⟨hzS₂, _⟩)
        · exact .inr hc
        · exact .inl hzP
        · exact .inr hzS₂
      · rintro (hzP | hzS₂)
        · exact .inr (.inl hzP)
        · exact by_cases (fun hzc : z = c ↦ .inl hzc) (fun hzc ↦ .inr (.inr ⟨hzS₂, hzc⟩))
    rw [hclosed a ha, hclosed b hb]

end SynchronousPendant

end Papers.arxiv_2511_12646
