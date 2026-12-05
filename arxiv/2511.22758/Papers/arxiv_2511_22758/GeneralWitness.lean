module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anders Rantzer, "Minimax Optimal Adaptive Control for Systems on Cones", arXiv:2511.22758,
https://arxiv.org/abs/2511.22758v1. Original paper copyright (c) 2025 Anders Rantzer, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2511.22758/README.md. -/

public import Papers.arxiv_2511_22758.GeneralProblem

/-!
# Concrete Non-Degenerate Witnesses and Counterexamples for Theorem 1

Concrete Euclidean-space witnesses and boundary counterexamples for the general conic minimax
optimal adaptive control problem (`Papers.«arxiv-2511.22758».GeneralProblem`, Sections 1 and 4 of
Anders Rantzer, *Minimax Optimal Adaptive Control for Systems on Cones*, `arXiv:2511.22758`,
`25cdcArxiv.tex`).

## Main declarations

- `exists_generalCone_bellman_witness`: non-degenerate `Fin 2` witness jointly inhabiting
  `satisfiesConeCostBound_coneBellmanFeedback` and `coneBellman_sufficiency_of_compact_slices`,
  with nontrivial cost cone `S ≠ ⊥`, non-singleton compact convex `Q`, and separation from `μ ≡ 0`.
- `counterexample_theorem1_argmin_unattained`: `Fin 1` counterexample showing `\arg\min` in
  `\eqref{eqn:controller}` (`lines 211–215`) can be unattained on unbounded `U`-slices.
- `exists_coneBellman_fixedPoint_converse_witness`: joint non-vacuous `Fin 2` witness inhabiting
  every hypothesis of `coneBellman_fixedPoint_converse`, exhibiting a nontrivial non-pointed
  cost-to-go dual cone `K` (`q₀ ∈ K`, `-q₀ ∈ K`, `q₀ ≠ 0`) and exact `0 = 0` on `K.polar`.
- `counterexample_general_converse_off_polar`: `Fin 1` sharpness counterexample showing that off
  `K.polar` on an empty next-step slice, `coneBellmanRHS K U Vcone z y v = ⊥ < ⊤ = ⨆ q ∈ K, ...`
  even when `S ≠ ⊥`, `Vcone ≠ ⊥`, `Vcone ≤ U.prodLp X`, and `∀ y ∈ X, ∃ v, mkYV y v ∈ U`.
-/

public section

open Set

namespace Papers.arxiv_2511_22758

section ConcreteWitness

private lemma witness_convexHull_pair_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {q₀ q₁ q : E} (hq : q ∈ convexHull ℝ ({q₀, q₁} : Set E)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ q = a • q₀ + b • q₁ := by
  let K : Set E := {x | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ x = a • q₀ + b • q₁}
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩ _ ⟨a₂, b₂, ha₂, hb₂, hab₂, rfl⟩ s t hs ht hst
    refine ⟨s * a₁ + t * a₂, s * b₁ + t * b₂, by positivity, by positivity, ?_, ?_⟩
    · linear_combination (s * hab₁) + (t * hab₂) + hst
    · simp only [smul_add, smul_smul]; module
  have hsub : ({q₀, q₁} : Set E) ⊆ K := by
    rintro _ (rfl | rfl)
    · exact ⟨1, 0, zero_le_one, le_rfl, add_zero 1, by simp⟩
    · exact ⟨0, 1, le_rfl, zero_le_one, zero_add 1, by simp⟩
  exact convexHull_min hsub hK_conv hq

private noncomputable def witnessU :
    ProperCone ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) where
  carrier := {w | w.fst ∈ ProperCone.nonnegOrthant (Fin 2) ∧
    w.snd ∈ ProperCone.nonnegOrthant (Fin 2) ∧ ∀ i : Fin 2, w.snd.ofLp i ≤ w.fst.ofLp i}
  add_mem' {a b} ha hb := ⟨(ProperCone.nonnegOrthant (Fin 2)).add_mem ha.1 hb.1,
    (ProperCone.nonnegOrthant (Fin 2)).add_mem ha.2.1 hb.2.1,
    fun i ↦ add_le_add (ha.2.2 i) (hb.2.2 i)⟩
  zero_mem' := ⟨(ProperCone.nonnegOrthant (Fin 2)).zero_mem,
    (ProperCone.nonnegOrthant (Fin 2)).zero_mem, fun _ ↦ le_rfl⟩
  smul_mem' c {a} ha := ⟨(ProperCone.nonnegOrthant (Fin 2)).smul_mem ha.1 c.2,
    (ProperCone.nonnegOrthant (Fin 2)).smul_mem ha.2.1 c.2,
    fun i ↦ mul_le_mul_of_nonneg_left (ha.2.2 i) c.2⟩
  isClosed' := by
    have heq : {w : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) |
        w.fst ∈ ProperCone.nonnegOrthant (Fin 2) ∧
        w.snd ∈ ProperCone.nonnegOrthant (Fin 2) ∧ ∀ i : Fin 2, w.snd.ofLp i ≤ w.fst.ofLp i} =
        ((WithLp.fstL 2 ℝ _ _) ⁻¹' (ProperCone.nonnegOrthant (Fin 2) : Set _)) ∩
        ((WithLp.sndL 2 ℝ _ _) ⁻¹' (ProperCone.nonnegOrthant (Fin 2) : Set _)) ∩
        ⋂ i : Fin 2, {w | w.snd.ofLp i ≤ w.fst.ofLp i} := by
      ext w; simp [and_assoc]
    rw [heq]
    refine (((ProperCone.nonnegOrthant (Fin 2)).isClosed.preimage
      (WithLp.fstL 2 ℝ _ _).continuous).inter
      ((ProperCone.nonnegOrthant (Fin 2)).isClosed.preimage
        (WithLp.sndL 2 ℝ _ _).continuous)).inter (isClosed_iInter fun i ↦ isClosed_le ?_ ?_)
    · exact (PiLp.continuous_apply 2 _ i).comp (WithLp.sndL 2 ℝ _ _).continuous
    · exact (PiLp.continuous_apply 2 _ i).comp (WithLp.fstL 2 ℝ _ _).continuous

private noncomputable def witnessV :
    ProperCone ℝ (ConeStepSpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) where
  carrier := {w | w.fst ∈ witnessU ∧ w.snd ∈ ProperCone.nonnegOrthant (Fin 2) ∧
    w.snd.ofLp 0 ≤ (1 / 2 : ℝ) * (w.fst.fst.ofLp 0 - w.fst.snd.ofLp 0) + w.snd.ofLp 1}
  add_mem' {a b} ha hb := by
    refine ⟨witnessU.add_mem ha.1 hb.1,
      (ProperCone.nonnegOrthant (Fin 2)).add_mem ha.2.1 hb.2.1, ?_⟩
    simp only [WithLp.add_fst, WithLp.add_snd, WithLp.ofLp_add, Pi.add_apply]
    linarith [ha.2.2, hb.2.2]
  zero_mem' := ⟨witnessU.zero_mem, (ProperCone.nonnegOrthant (Fin 2)).zero_mem, by simp⟩
  smul_mem' c {a} ha := by
    refine ⟨witnessU.smul_mem ha.1 c.2, (ProperCone.nonnegOrthant (Fin 2)).smul_mem ha.2.1 c.2, ?_⟩
    change (c : ℝ) * (WithLp.snd a).ofLp 0 ≤ (1 / 2 : ℝ) * ((c : ℝ) * (WithLp.fst a).fst.ofLp 0 -
      (c : ℝ) * (WithLp.fst a).snd.ofLp 0) + (c : ℝ) * (WithLp.snd a).ofLp 1
    nlinarith [ha.2.2, c.2]
  isClosed' := by
    have heq : {w : ConeStepSpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) |
        w.fst ∈ witnessU ∧ w.snd ∈ ProperCone.nonnegOrthant (Fin 2) ∧
        w.snd.ofLp 0 ≤ (1 / 2 : ℝ) * (w.fst.fst.ofLp 0 - w.fst.snd.ofLp 0) + w.snd.ofLp 1} =
        ((WithLp.fstL 2 ℝ _ _) ⁻¹' (witnessU : Set _)) ∩
        ((WithLp.sndL 2 ℝ _ _) ⁻¹' (ProperCone.nonnegOrthant (Fin 2) : Set _)) ∩
        {w | w.snd.ofLp 0 ≤ (1 / 2 : ℝ) * (w.fst.fst.ofLp 0 - w.fst.snd.ofLp 0) +
          w.snd.ofLp 1} := by
      ext w; simp [and_assoc]
    rw [heq]
    refine ((witnessU.isClosed.preimage (WithLp.fstL 2 ℝ _ _).continuous).inter
      ((ProperCone.nonnegOrthant (Fin 2)).isClosed.preimage
        (WithLp.sndL 2 ℝ _ _).continuous)).inter (isClosed_le ?_ ?_)
    · exact (PiLp.continuous_apply 2 _ 0).comp (WithLp.sndL 2 ℝ _ _).continuous
    · have hf0 : Continuous (fun w : ConeStepSpace (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)) ↦ w.fst.fst.ofLp 0) :=
        (PiLp.continuous_apply 2 _ 0).comp
          ((WithLp.fstL 2 ℝ _ _).continuous.comp (WithLp.fstL 2 ℝ _ _).continuous)
      have hf1 : Continuous (fun w : ConeStepSpace (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)) ↦ w.fst.snd.ofLp 0) :=
        (PiLp.continuous_apply 2 _ 0).comp
          ((WithLp.sndL 2 ℝ _ _).continuous.comp (WithLp.fstL 2 ℝ _ _).continuous)
      have hs1 : Continuous (fun w : ConeStepSpace (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)) ↦ w.snd.ofLp 1) :=
        (PiLp.continuous_apply 2 _ 1).comp (WithLp.sndL 2 ℝ _ _).continuous
      exact (continuous_const.mul (hf0.sub hf1)).add hs1

private noncomputable def witnessRayCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : E) (hs : s ≠ 0) : ProperCone ℝ E where
  carrier := {c • s | (c : ℝ) (_ : 0 ≤ c)}
  add_mem' := by
    rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    exact ⟨c₁ + c₂, add_nonneg hc₁ hc₂, add_smul c₁ c₂ s⟩
  zero_mem' := ⟨0, le_rfl, zero_smul ℝ s⟩
  smul_mem' d := by rintro _ ⟨c, hc, rfl⟩; exact ⟨d.1 * c, mul_nonneg d.2 hc, mul_smul d.1 c s⟩
  isClosed' := by
    have hss : 0 < inner ℝ s s :=
      (real_inner_self_eq_norm_sq s).symm ▸ sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hs)
    have heq : {c • s | (c : ℝ) (_ : 0 ≤ c)} =
        {x | 0 ≤ inner ℝ s x} ∩ {x | x - (inner ℝ s x / inner ℝ s s) • s = 0} := by
      ext x
      refine ⟨?_, fun ⟨h0, hsub⟩ ↦
        ⟨inner ℝ s x / inner ℝ s s, div_nonneg h0 hss.le, (sub_eq_zero.mp hsub).symm⟩⟩
      rintro ⟨c, hc, rfl⟩
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, inner_smul_right,
        mul_div_cancel_right₀ _ hss.ne', sub_self]
      exact ⟨mul_nonneg hc hss.le, trivial⟩
    rw [heq]
    refine (isClosed_le continuous_const (continuous_const.inner continuous_id)).inter
      (isClosed_eq (continuous_id.sub
        (((continuous_const.inner continuous_id).div_const (inner ℝ s s)).smul continuous_const))
        continuous_const)

/-- **Concrete intended-domain witness on `EuclideanSpace ℝ (Fin 2)`**: constructs nontrivial
proper cones `X = ℝ²₊`, `U = {(y, v) : 0 ≤ v ≤ y}`, `Vcone ≤ U × X`, a nontrivial single-ray
cost cone `S ≠ ⊥`, generator `S₀ = {s}`, and `Q = conv {q₀, q₁}` jointly satisfying every
hypothesis of `satisfiesConeCostBound_coneBellmanFeedback` and
`coneBellman_sufficiency_of_compact_slices`, while exhibiting a valid 2-step trajectory starting
at `y 0 = 0` where `fun _ _ ↦ 0` violates the cost bound. -/
theorem exists_generalCone_bellman_witness :
    ∃ (X : ProperCone ℝ (EuclideanSpace ℝ (Fin 2)))
      (U : ProperCone ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))))
      (Vcone S : ProperCone ℝ (ConeStepSpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))))
      (S₀ : Set (ConeStepSpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))))
      (Q : Set (ConeBellmanDual (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))),
      S ≠ ⊥ ∧ Q.Nonempty ∧ IsCompact Q ∧ Convex ℝ Q ∧ (∃ q₀ ∈ Q, ∃ q₁ ∈ Q, q₀ ≠ q₁) ∧
      (∀ s ∈ S₀, mkBellman s 0 0 ∈ Q) ∧
      (∀ z : ConeStepSpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
        (∀ s ∈ S₀, inner ℝ s z ≤ 0) → ∀ s ∈ S, inner ℝ s z ≤ 0) ∧
      (∀ y ∈ X, ∃ v : EuclideanSpace ℝ (Fin 2), mkYV y v ∈ U) ∧ Vcone ≤ U.prodLp X ∧
      (∀ z y v, mkYV y v ∈ U →
        coneBellmanRHS Q U Vcone z y v ≤ (coneBellmanVal Q z y v : EReal)) ∧
      (∀ z y, y ∈ X → (∃ v : EuclideanSpace ℝ (Fin 2), mkYV y v ∈ U) →
        ∃ v : EuclideanSpace ℝ (Fin 2), mkYV y v ∈ U ∧
          ∀ v' : EuclideanSpace ℝ (Fin 2), mkYV y v' ∈ U →
            coneBellmanVal Q z y v ≤ coneBellmanVal Q z y v') ∧
      SatisfiesConeCostBound U Vcone S (coneBellmanFeedback Q U) ∧
      ¬ SatisfiesConeCostBound U Vcone S (fun _ _ ↦ 0) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let s : ConeStepSpace E2 E2 := mkStep (!₂[-1, 0]) (!₂[1, 0]) (!₂[3, -3])
  have hs_ne : s ≠ 0 := by
    intro h0
    have hval := congrArg (fun w : ConeStepSpace E2 E2 ↦ w.fst.fst.ofLp 0) h0
    norm_num [s] at hval
  let X : ProperCone ℝ E2 := ProperCone.nonnegOrthant (Fin 2)
  let U : ProperCone ℝ (WithLp 2 (E2 × E2)) := witnessU
  let Vcone : ProperCone ℝ (ConeStepSpace E2 E2) := witnessV
  let S : ProperCone ℝ (ConeStepSpace E2 E2) := witnessRayCone s hs_ne
  let S₀ : Set (ConeStepSpace E2 E2) := {s}
  let q₀ : ConeBellmanDual E2 E2 := mkBellman s 0 0
  let q₁ : ConeBellmanDual E2 E2 := mkBellman s (!₂[1 / 2, 0]) (!₂[-(1 / 2), 0])
  let Q : Set (ConeBellmanDual E2 E2) := convexHull ℝ ({q₀, q₁} : Set (ConeBellmanDual E2 E2))
  have hS_ne : S ≠ ⊥ := fun hbot ↦ by
    have hmem : s ∈ (⊥ : ProperCone ℝ (ConeStepSpace E2 E2)) :=
      hbot ▸ (⟨1, zero_le_one, one_smul ℝ s⟩ : s ∈ S)
    exact hs_ne hmem
  have hQ_ne : Q.Nonempty := ⟨q₀, subset_convexHull ℝ _ (by simp)⟩
  have hQ_comp : IsCompact Q := (Set.toFinite ({q₀, q₁} : Set _)).isCompact_convexHull ℝ
  have hQ_conv : Convex ℝ Q := convex_convexHull ℝ _
  have hq0_mem : q₀ ∈ Q := subset_convexHull ℝ _ (by simp)
  have hq1_mem : q₁ ∈ Q := subset_convexHull ℝ _ (by simp)
  have hq_distinct : q₀ ≠ q₁ := fun h ↦ by
    have hv := congrArg (fun q : ConeBellmanDual E2 E2 ↦ q.snd.fst.ofLp 0) h
    norm_num [q₀, q₁] at hv
  have hS₀_sub : ∀ s' ∈ S₀, mkBellman s' 0 0 ∈ Q := by rintro s' rfl; exact hq0_mem
  have hS₀_gen : ∀ z : ConeStepSpace E2 E2, (∀ s' ∈ S₀, inner ℝ s' z ≤ 0) →
      ∀ s' ∈ S, inner ℝ s' z ≤ 0 := by
    rintro z hz _ ⟨c, hc, rfl⟩
    rw [inner_smul_left, RCLike.conj_to_real]
    exact mul_nonpos_of_nonneg_of_nonpos hc (hz s rfl)
  have hUX : ∀ y ∈ X, ∃ v : E2, mkYV y v ∈ U := fun y hy ↦ ⟨y, hy, hy, fun _ ↦ le_rfl⟩
  have hVsub : Vcone ≤ U.prodLp X := fun _ hw ↦ ProperCone.mem_prodLp_iff.mpr ⟨hw.1, hw.2.1⟩
  have hinner_s : ∀ (y v ξ : E2), inner ℝ s (mkStep y v ξ) =
      -y.ofLp 0 + v.ofLp 0 + 3 * ξ.ofLp 0 - 3 * ξ.ofLp 1 := by
    intro y v ξ
    simp only [s, inner_mkStep, mkStep_fst, mkStep_snd, mkYV_fst, mkYV_snd, E2,
      PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, RCLike.conj_to_real]
    ring
  have hinner_q0 : ∀ (z : ConeStepSpace E2 E2) (y v : E2),
      inner ℝ q₀ (mkBellman z y v) = inner ℝ s z := fun _ _ _ ↦ by simp [q₀]
  have hinner_q1 : ∀ (z : ConeStepSpace E2 E2) (y v : E2),
      inner ℝ q₁ (mkBellman z y v) = inner ℝ s z + (1 / 2 : ℝ) * (y.ofLp 0 - v.ofLp 0) := by
    intro z y v
    simp only [q₁, inner_mkBellman, mkBellman_fst, mkBellman_snd, mkYV_fst, mkYV_snd, E2,
      PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, RCLike.conj_to_real]
    ring
  have hBellman : ∀ z y v, mkYV y v ∈ U →
      coneBellmanRHS Q U Vcone z y v ≤ (coneBellmanVal Q z y v : EReal) := by
    intro z y v _
    rw [coneBellmanRHS_apply]
    refine iSup₂_le fun q hq ↦ iSup₂_le fun ξ hξ ↦ ?_
    obtain ⟨a, b, _, _, hab, rfl⟩ := witness_convexHull_pair_mem hq
    refine iInf₂_le_of_le ξ ⟨hξ.2.1, hξ.2.1, fun _ ↦ le_rfl⟩ (EReal.coe_le_coe_iff.mpr ?_)
    have hval_q : inner ℝ (a • q₀ + b • q₁) (mkBellman (z + mkStep y v ξ) ξ ξ) =
        inner ℝ s z + inner ℝ s (mkStep y v ξ) := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, hinner_q0, hinner_q1, inner_add_right]
      simp only [sub_self, mul_zero, add_zero]
      linear_combination (inner ℝ s z + inner ℝ s (mkStep y v ξ)) * hab
    have hξ_bd : ξ.ofLp 0 ≤ (1 / 2 : ℝ) * (y.ofLp 0 - v.ofLp 0) + ξ.ofLp 1 := hξ.2.2
    rw [hval_q, hinner_s]
    have hq1_le : inner ℝ s z + (-y.ofLp 0 + v.ofLp 0 + 3 * ξ.ofLp 0 - 3 * ξ.ofLp 1) ≤
        inner ℝ q₁ (mkBellman z y v) := by rw [hinner_q1]; linarith
    exact hq1_le.trans (inner_le_coneBellmanVal hQ_comp hq1_mem z y v)
  have hAtt : ∀ z y, y ∈ X → (∃ v : E2, mkYV y v ∈ U) →
      ∃ v : E2, mkYV y v ∈ U ∧
        ∀ v' : E2, mkYV y v' ∈ U → coneBellmanVal Q z y v ≤ coneBellmanVal Q z y v' := by
    intro z y hy _
    refine ⟨y, ⟨hy, hy, fun _ ↦ le_rfl⟩, fun v' _ ↦ ?_⟩
    rw [coneBellmanVal_le_iff hQ_ne hQ_comp]
    intro q hq
    obtain ⟨a, b, _, _, hab, rfl⟩ := witness_convexHull_pair_mem hq
    have hval_yy : inner ℝ (a • q₀ + b • q₁) (mkBellman z y y) = inner ℝ s z := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, hinner_q0, hinner_q1]
      simp only [sub_self, mul_zero, add_zero]
      linear_combination (inner ℝ s z) * hab
    rw [hval_yy, ← hinner_q0 z y v']
    exact inner_le_coneBellmanVal hQ_comp hq0_mem z y v'
  have hSat := satisfiesConeCostBound_coneBellmanFeedback
    hQ_ne hQ_comp hQ_conv hS₀_sub hS₀_gen hUX hVsub hBellman hAtt
  have hNotZero : ¬ SatisfiesConeCostBound U Vcone S (fun _ _ ↦ 0) := by
    intro hzero
    let y : ℕ → E2 := fun | 0 => 0 | 1 => !₂[1, 1] | _ + 2 => !₂[1 / 2, 0]
    have hpref : IsValidConePrefix U Vcone (fun _ _ ↦ 0) y 2 := by
      refine ⟨rfl, fun t ht ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht0 | rfl
      · obtain rfl : t = 0 := Nat.lt_one_iff.mp ht0
        exact ⟨⟨(ProperCone.nonnegOrthant (Fin 2)).zero_mem,
          (ProperCone.nonnegOrthant (Fin 2)).zero_mem, fun _ ↦ le_rfl⟩,
          ⟨(ProperCone.nonnegOrthant (Fin 2)).zero_mem,
            (ProperCone.nonnegOrthant (Fin 2)).zero_mem, fun _ ↦ le_rfl⟩,
          fun i ↦ by fin_cases i <;> norm_num [y], by norm_num [y]⟩
      · have hy1U : mkYV (y 1) (0 : E2) ∈ U :=
          ⟨fun i ↦ by fin_cases i <;> norm_num [y],
            (ProperCone.nonnegOrthant (Fin 2)).zero_mem, fun i ↦ by fin_cases i <;> norm_num [y]⟩
        exact ⟨hy1U, hy1U, fun i ↦ by fin_cases i <;> norm_num [y], by norm_num [y]⟩
    have hle := hzero.2 y 2 hpref s ⟨1, zero_le_one, one_smul ℝ s⟩
    rw [inner_trajectorySum, Finset.sum_range_succ, Finset.sum_range_one, hinner_s, hinner_s] at hle
    norm_num [y] at hle
  exact ⟨X, U, Vcone, S, S₀, Q, hS_ne, hQ_ne, hQ_comp, hQ_conv,
    ⟨q₀, hq0_mem, q₁, hq1_mem, hq_distinct⟩, hS₀_sub, hS₀_gen, hUX, hVsub,
    hBellman, hAtt, hSat, hNotZero⟩

/-- **Counterexample to unguarded `argmin` attainment (`25cdcArxiv.tex`, `\label{eqn:controller}`,
`lines 211–215`)**: on genuine proper cones `X = ℝ₊`, `U = ℝ₊ × ℝ₊`, and
`V = {((y, v), 0) : (y, v) ∈ U}` in `EuclideanSpace ℝ (Fin 1)` (satisfying
`∀ y ∈ X, ∃ v, (y, v) ∈ U` and `V ≤ U.prodLp X`) and compact convex `Q = {mkBellman 0 0 (-1)}`,
the feasible action slice `{v | mkYV 0 v ∈ U}` is unbounded and `v ↦ coneBellmanVal Q 0 0 v` has
no global minimizer. -/
theorem counterexample_theorem1_argmin_unattained :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let X : ProperCone ℝ E1 := ProperCone.nonnegOrthant (Fin 1)
    let U : ProperCone ℝ (WithLp 2 (E1 × E1)) := X.prodLp X
    let q : ConeBellmanDual E1 E1 := mkBellman 0 0 (!₂[-1])
    let Q : Set (ConeBellmanDual E1 E1) := {q}
    (∀ y ∈ X, ∃ v : E1, mkYV y v ∈ U) ∧
      ¬ ∃ v : E1, mkYV 0 v ∈ U ∧
        ∀ v' : E1, mkYV 0 v' ∈ U → coneBellmanVal Q 0 0 v ≤ coneBellmanVal Q 0 0 v' := by
  intro E1 X U q Q
  refine ⟨fun y hy ↦ ⟨0, ProperCone.mem_prodLp_iff.mpr ⟨hy, X.zero_mem⟩⟩, ?_⟩
  rintro ⟨v, hvU, hvmin⟩
  have hv0 : 0 ≤ v.ofLp 0 := (ProperCone.mem_prodLp_iff.mp hvU).2 0
  have hv'U : mkYV (0 : E1) (v + !₂[1]) ∈ U := by
    rw [ProperCone.mem_prodLp_iff]
    refine ⟨X.zero_mem, fun i ↦ ?_⟩
    fin_cases i
    change 0 ≤ v.ofLp 0 + 1
    linarith
  have hle := hvmin (v + !₂[1]) hv'U
  have hval : ∀ w : E1, coneBellmanVal Q 0 0 w = -(w.ofLp 0) := by
    intro w
    rw [coneBellmanVal_apply, Set.image_singleton, csSup_singleton]
    simp only [q, inner_mkBellman, mkBellman_snd, mkYV_snd, inner_zero_right, zero_add, E1,
      PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.cons_val_zero, RCLike.inner_apply, RCLike.conj_to_real]
    ring
  rw [hval, hval] at hle
  change -v.ofLp 0 ≤ -(v.ofLp 0 + 1) at hle
  linarith

/-- **Joint non-vacuous witness for `coneBellman_fixedPoint_converse`**: on `witnessU, witnessV`,
`S = witnessRayCone s ≠ ⊥` (`Fin 2`), `μ t ys := ys (Fin.last t)` satisfies
`SatisfiesConeCostBound`, `fun _ _ ↦ 0` fails it, every `q ∈ costToGoCone witnessU witnessV μ`
satisfies `hLin` (with `coneBellmanSingleBackup` finite and exact linear on `witnessU`),
`costToGoCone witnessU witnessV μ` is non-pointed (`∃ q₀ ∈ K, -q₀ ∈ K ∧ q₀ ≠ 0`), and
`coneBellman_fixedPoint_converse` yields the maximal cost-to-go cone `K`. -/
theorem exists_coneBellman_fixedPoint_converse_witness :
    let E2 := EuclideanSpace ℝ (Fin 2)
    ∃ (U : ProperCone ℝ (WithLp 2 (E2 × E2))) (Vcone S : ProperCone ℝ (ConeStepSpace E2 E2))
      (μ : ConeControlLaw E2 E2),
      S ≠ ⊥ ∧ SatisfiesConeCostBound U Vcone S μ ∧
      ¬ SatisfiesConeCostBound U Vcone S (fun _ _ ↦ 0) ∧
      (∀ q ∈ costToGoCone U Vcone μ,
        (∀ z y v, mkYV y v ∈ U → mkBellman z y v ∈ (costToGoCone U Vcone μ).polar →
          coneBellmanSingleBackup U Vcone q z y v ≠ ⊤) ∧
        ((∀ z y v, mkYV y v ∈ U → coneBellmanSingleBackup U Vcone q z y v = ⊥) ∨
          ∃ q' : ConeBellmanDual E2 E2,
            (∀ (y : ℕ → E2) (t : ℕ), IsValidConePrefix U Vcone μ y t →
              coneBellmanSingleBackup U Vcone q (trajectorySum μ y t) (y t)
                (μ t fun k ↦ y k) ≠ ⊥) ∧
            ∀ z y v, mkYV y v ∈ U →
              coneBellmanSingleBackup U Vcone q z y v ≠ ⊥ →
              coneBellmanSingleBackup U Vcone q z y v ≠ ⊤ →
              coneBellmanSingleBackup U Vcone q z y v = (inner ℝ q' (mkBellman z y v) : EReal))) ∧
      (let K := costToGoCone U Vcone μ;
        (∃ q₀ : ConeBellmanDual E2 E2, q₀ ∈ K ∧ -q₀ ∈ K ∧ q₀ ≠ 0) ∧
        (fun s ↦ mkBellman s 0 0) '' (S : Set (ConeStepSpace E2 E2)) ⊆ (K : Set _) ∧
        (∀ z y v, mkYV y v ∈ U → coneBellmanRHS (K : Set _) U Vcone z y v ≤
          ⨆ q ∈ (K : Set _), (inner ℝ q (mkBellman z y v) : EReal)) ∧
        (∀ z y v, mkYV y v ∈ U → mkBellman z y v ∈ K.polar →
          ({ξ : E2 | mkStep y v ξ ∈ Vcone}).Nonempty →
          coneBellmanRHS (K : Set _) U Vcone z y v = 0 ∧
            (⨆ q ∈ (K : Set _), (inner ℝ q (mkBellman z y v) : EReal)) = 0)) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let s : ConeStepSpace E2 E2 := mkStep (!₂[-1, 0]) (!₂[1, 0]) (!₂[3, -3])
  have hs_ne : s ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun w : ConeStepSpace E2 E2 ↦ w.fst.fst.ofLp 0) h0
    norm_num [s] at hv
  let S : ProperCone ℝ (ConeStepSpace E2 E2) := witnessRayCone s hs_ne
  let μ : ConeControlLaw E2 E2 := fun t ys ↦ ys (Fin.last t)
  have hS_ne : S ≠ ⊥ := fun hbot ↦ by
    have hmem : s ∈ (⊥ : ProperCone ℝ (ConeStepSpace E2 E2)) :=
      hbot ▸ (⟨1, zero_le_one, one_smul ℝ s⟩ : s ∈ S)
    exact hs_ne hmem
  have hSat : SatisfiesConeCostBound witnessU witnessV S μ := by
    refine ⟨fun y t hpref ↦ ?_, fun y t hpref s' hs' ↦ ?_⟩
    · cases t with
      | zero =>
        change mkYV (y 0) (y 0) ∈ witnessU
        rw [hpref.1]
        exact witnessU.zero_mem
      | succ k =>
        obtain ⟨_, hV⟩ := hpref.2 k (Nat.lt_succ_self k)
        exact ⟨hV.2.1, hV.2.1, fun _ ↦ le_rfl⟩
    · obtain ⟨c, hc, rfl⟩ := hs'
      rw [inner_smul_left, RCLike.conj_to_real]
      refine mul_nonpos_of_nonneg_of_nonpos hc ?_
      rw [inner_trajectorySum]; refine Finset.sum_nonpos fun k hk ↦ ?_
      have hbd := (hpref.2 k (Finset.mem_range.mp hk)).2.2.2
      dsimp only [μ] at hbd ⊢
      simp only [Fin.val_last, mkStep_fst, mkStep_snd, mkYV_fst, mkYV_snd,
        sub_self, mul_zero, zero_add] at hbd ⊢
      have hterm : inner ℝ s (mkStep (y k) (y k) (y (k + 1))) =
          3 * ((y (k + 1)).ofLp 0 - (y (k + 1)).ofLp 1) := by
        simp only [s, inner_mkStep, mkStep_fst, mkStep_snd, mkYV_fst, mkYV_snd, E2,
          PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          RCLike.inner_apply, RCLike.conj_to_real]; ring
      rw [hterm]; linarith
  have hNotZero : ¬ SatisfiesConeCostBound witnessU witnessV S (fun _ _ ↦ 0) := by
    intro h0
    let y : ℕ → E2 := fun | 0 => 0 | 1 => !₂[1, 1] | _ + 2 => !₂[1 / 2, 0]
    have hpref : IsValidConePrefix witnessU witnessV (fun _ _ ↦ 0) y 2 := by
      refine ⟨rfl, fun t ht ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht0 | rfl
      · obtain rfl : t = 0 := Nat.lt_one_iff.mp ht0
        exact ⟨witnessU.zero_mem, witnessU.zero_mem, fun i ↦ by fin_cases i <;> norm_num [y],
          by norm_num [y]⟩
      · have hy1 : mkYV (y 1) (0 : E2) ∈ witnessU :=
          ⟨fun i ↦ by fin_cases i <;> norm_num [y], (ProperCone.nonnegOrthant (Fin 2)).zero_mem,
            fun i ↦ by fin_cases i <;> norm_num [y]⟩
        exact ⟨hy1, hy1, fun i ↦ by fin_cases i <;> norm_num [y], by norm_num [y]⟩
    have hle := h0.2 y 2 hpref s ⟨1, zero_le_one, one_smul ℝ s⟩
    rw [inner_trajectorySum, Finset.sum_range_succ, Finset.sum_range_one] at hle
    simp only [s, inner_mkStep, mkStep_fst, mkStep_snd, mkYV_fst, mkYV_snd, E2,
      PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, RCLike.conj_to_real] at hle; norm_num [y] at hle
  have hLin : ∀ q ∈ costToGoCone witnessU witnessV μ,
      (∀ z y v, mkYV y v ∈ witnessU → mkBellman z y v ∈ (costToGoCone witnessU witnessV μ).polar →
        coneBellmanSingleBackup witnessU witnessV q z y v ≠ ⊤) ∧
      ((∀ z y v, mkYV y v ∈ witnessU → coneBellmanSingleBackup witnessU witnessV q z y v = ⊥) ∨
        ∃ q' : ConeBellmanDual E2 E2,
          (∀ (y : ℕ → E2) (t : ℕ), IsValidConePrefix witnessU witnessV μ y t →
            coneBellmanSingleBackup witnessU witnessV q (trajectorySum μ y t) (y t)
              (μ t fun k ↦ y k) ≠ ⊥) ∧
          ∀ z y v, mkYV y v ∈ witnessU →
            coneBellmanSingleBackup witnessU witnessV q z y v ≠ ⊥ →
            coneBellmanSingleBackup witnessU witnessV q z y v ≠ ⊤ →
            coneBellmanSingleBackup witnessU witnessV q z y v =
              (inner ℝ q' (mkBellman z y v) : EReal)) := by
    intro q hq
    have hξ_nonpos : ∀ ξ : E2, 0 ≤ ξ.ofLp 0 → 0 ≤ ξ.ofLp 1 → ξ.ofLp 0 ≤ ξ.ofLp 1 →
        inner ℝ q (mkBellman (mkStep 0 0 ξ) ξ ξ) ≤ 0 := by
      intro ξ hξ0 hξ1 hξ01
      let y1 : ℕ → E2 := fun k ↦ if k = 0 then 0 else ξ
      have hpref : IsValidConePrefix witnessU witnessV μ y1 1 := by
        refine ⟨rfl, fun k hk ↦ ?_⟩
        obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
        have hy0 : y1 0 = 0 := rfl
        have hμ0 : μ 0 (fun j ↦ y1 j) = 0 := rfl
        rw [hy0, hμ0]
        exact ⟨witnessU.zero_mem, witnessU.zero_mem,
          fun i ↦ by fin_cases i <;> simpa [y1], by simp [y1, hξ01]⟩
      have hq1 := (mem_costToGoCone_iff.mp hq) y1 1 hpref
      simpa [y1, μ, trajectorySum_succ, trajectorySum_zero] using hq1
    have hq_01 := hξ_nonpos !₂[0, 1] le_rfl zero_le_one zero_le_one
    have hq_11 := hξ_nonpos !₂[1, 1] zero_le_one zero_le_one le_rfl
    let a := q.fst.snd + q.snd.fst; let b := q.snd.snd
    let c : Fin 2 → ℝ := fun i ↦ a.ofLp i + min (b.ofLp i) 0
    have hexpand : ∀ (z : ConeStepSpace E2 E2) (y v ξ ν : E2),
        inner ℝ q (mkBellman (z + mkStep y v ξ) ξ ν) =
          inner ℝ q.fst z + inner ℝ q.fst.fst (mkYV y v) +
            (a.ofLp 0 * ξ.ofLp 0 + a.ofLp 1 * ξ.ofLp 1) +
            (b.ofLp 0 * ν.ofLp 0 + b.ofLp 1 * ν.ofLp 1) := by
      intro z y v ξ ν
      simp only [a, b, inner_mkBellman, inner_add_right, inner_mkStep, inner_mkYV, E2,
        PiLp.inner_apply, WithLp.ofLp_add, Pi.add_apply, Fin.sum_univ_two, RCLike.inner_apply,
        RCLike.conj_to_real]
      ring
    have hc1 : c 1 ≤ 0 := by
      simp only [c, a, b, WithLp.ofLp_add, Pi.add_apply]
      simp only [inner_mkBellman, inner_mkStep, PiLp.inner_apply, Fin.sum_univ_two,
        RCLike.inner_apply, RCLike.conj_to_real, Matrix.cons_val_zero, Matrix.cons_val_one,
        WithLp.ofLp_zero, Pi.zero_apply, one_mul] at hq_01
      linarith [min_le_left (q.snd.snd.ofLp 1) 0]
    have hc01 : c 0 + c 1 ≤ 0 := by
      simp only [c, a, b, WithLp.ofLp_add, Pi.add_apply]
      simp only [inner_mkBellman, inner_mkStep, PiLp.inner_apply, Fin.sum_univ_two,
        RCLike.inner_apply, RCLike.conj_to_real, Matrix.cons_val_zero, Matrix.cons_val_one,
        WithLp.ofLp_zero, Pi.zero_apply, one_mul] at hq_11
      linarith [min_le_left (q.snd.snd.ofLp 0) 0, min_le_left (q.snd.snd.ofLp 1) 0]
    let q' : ConeBellmanDual E2 E2 :=
      if c 0 ≤ 0 then mkBellman q.fst q.fst.fst.fst q.fst.fst.snd
      else mkBellman q.fst (q.fst.fst.fst + !₂[c 0 / 2, 0]) (q.fst.fst.snd + !₂[-(c 0 / 2), 0])
    have heval : ∀ z y v, mkYV y v ∈ witnessU →
        coneBellmanSingleBackup witnessU witnessV q z y v =
          (inner ℝ q' (mkBellman z y v) : EReal) := by
      intro z y v hyU
      have hq'val : inner ℝ q' (mkBellman z y v) =
          inner ℝ q.fst z + inner ℝ q.fst.fst (mkYV y v) +
            max 0 (c 0 / 2) * (y.ofLp 0 - v.ofLp 0) := by
        simp only [q']
        split_ifs with hc0
        · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hc0 (by norm_num))]
          simp only [inner_mkBellman, mkBellman_fst, mkBellman_snd, mkYV_fst, mkYV_snd,
            inner_mkYV, zero_mul, add_zero]
          ring
        · rw [max_eq_right (div_nonneg (not_le.mp hc0).le (by norm_num))]
          simp only [inner_mkBellman, mkBellman_fst, mkBellman_snd, mkYV_fst, mkYV_snd,
            inner_mkYV, E2, PiLp.inner_apply, WithLp.ofLp_add, Pi.add_apply, Fin.sum_univ_two,
            RCLike.inner_apply, RCLike.conj_to_real, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
      refine le_antisymm ?_ ?_
      · rw [coneBellmanSingleBackup_apply]; refine iSup₂_le fun ξ hξ ↦ ?_
        let ν₀ : E2 := WithLp.toLp 2 fun i ↦ if 0 ≤ b.ofLp i then 0 else ξ.ofLp i
        have hν₀ : mkYV ξ ν₀ ∈ witnessU := ⟨hξ.2.1,
          fun i ↦ by dsimp [ν₀]; split_ifs <;> [exact le_rfl; exact hξ.2.1 i],
          fun i ↦ by dsimp [ν₀]; split_ifs <;> [exact hξ.2.1 i; exact le_rfl]⟩
        refine iInf₂_le_of_le ν₀ hν₀ (EReal.coe_le_coe_iff.mpr ?_)
        rw [hexpand, hq'val]
        have hb0 : b.ofLp 0 * ν₀.ofLp 0 = min (b.ofLp 0) 0 * ξ.ofLp 0 := by
          dsimp [ν₀]
          split_ifs with h
          · rw [mul_zero, min_eq_right h, zero_mul]
          · rw [min_eq_left (not_le.mp h).le]
        have hb1 : b.ofLp 1 * ν₀.ofLp 1 = min (b.ofLp 1) 0 * ξ.ofLp 1 := by
          dsimp [ν₀]
          split_ifs with h
          · rw [mul_zero, min_eq_right h, zero_mul]
          · rw [min_eq_left (not_le.mp h).le]
        have hsum_c : (a.ofLp 0 * ξ.ofLp 0 + a.ofLp 1 * ξ.ofLp 1) +
            (b.ofLp 0 * ν₀.ofLp 0 + b.ofLp 1 * ν₀.ofLp 1) =
            c 0 * ξ.ofLp 0 + c 1 * ξ.ofLp 1 := by simp only [c, hb0, hb1]; ring
        rw [add_assoc (inner ℝ q.fst z + inner ℝ q.fst.fst (mkYV y v)), hsum_c]
        have hξ0 : 0 ≤ ξ.ofLp 0 := hξ.2.1 0; have hξ1 : 0 ≤ ξ.ofLp 1 := hξ.2.1 1
        have hξbd : ξ.ofLp 0 ≤ (1 / 2 : ℝ) * (y.ofLp 0 - v.ofLp 0) + ξ.ofLp 1 := hξ.2.2
        have hyv0 : 0 ≤ y.ofLp 0 - v.ofLp 0 := sub_nonneg.mpr (hyU.2.2 0)
        by_cases hc0 : c 0 ≤ 0
        · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hc0 (by norm_num)), zero_mul]
          nlinarith [mul_nonpos_of_nonpos_of_nonneg hc0 hξ0, mul_nonpos_of_nonpos_of_nonneg hc1 hξ1]
        · have hc0p : 0 ≤ c 0 := (not_le.mp hc0).le
          rw [max_eq_right (div_nonneg hc0p (by norm_num))]
          nlinarith [mul_nonneg hc0p (sub_nonneg.mpr hξbd),
            mul_nonpos_of_nonpos_of_nonneg hc01 hξ1]
      · rw [coneBellmanSingleBackup_apply]
        let ξ₀ : E2 := if c 0 ≤ 0 then 0 else !₂[(1 / 2 : ℝ) * (y.ofLp 0 - v.ofLp 0), 0]
        have hyv0 : 0 ≤ y.ofLp 0 - v.ofLp 0 := sub_nonneg.mpr (hyU.2.2 0)
        have hξ₀ : mkStep y v ξ₀ ∈ witnessV := by
          refine ⟨hyU, fun i ↦ ?_, ?_⟩ <;> dsimp [ξ₀] <;> split_ifs
          · simp
          · fin_cases i <;> [exact mul_nonneg (by norm_num) hyv0; exact le_rfl]
          · simp [hyv0]
          · simp
        refine le_iSup₂_of_le ξ₀ hξ₀ (le_iInf₂ fun ν hν ↦ EReal.coe_le_coe_iff.mpr ?_)
        rw [hexpand, hq'val]
        have hν_ge : ∀ i : Fin 2, min (b.ofLp i) 0 * ξ₀.ofLp i ≤ b.ofLp i * ν.ofLp i := fun i ↦ by
          by_cases hb : 0 ≤ b.ofLp i
          · rw [min_eq_right hb, zero_mul]; exact mul_nonneg hb (hν.2.1 i)
          · rw [min_eq_left (not_le.mp hb).le]
            exact mul_le_mul_of_nonpos_left (hν.2.2 i) (not_le.mp hb).le
        have hc_ge : max 0 (c 0 / 2) * (y.ofLp 0 - v.ofLp 0) ≤
            c 0 * ξ₀.ofLp 0 + c 1 * ξ₀.ofLp 1 := by
          dsimp [ξ₀]; split_ifs with hc0
          · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hc0 (by norm_num))]; simp
          · rw [max_eq_right (div_nonneg (not_le.mp hc0).le (by norm_num))]; simp; ring_nf; rfl
        have hlin_sum : c 0 * ξ₀.ofLp 0 + c 1 * ξ₀.ofLp 1 ≤
            (a.ofLp 0 * ξ₀.ofLp 0 + a.ofLp 1 * ξ₀.ofLp 1) +
              (b.ofLp 0 * ν.ofLp 0 + b.ofLp 1 * ν.ofLp 1) := by
          simp only [c]; linarith [hν_ge 0, hν_ge 1]
        linarith [hc_ge, hlin_sum]
    refine ⟨fun z y v hv _ ↦ by rw [heval z y v hv]; exact EReal.coe_ne_top _, Or.inr ⟨q',
      fun y t hpref ↦ by rw [heval _ _ _ (hSat.1 y t hpref)]; exact EReal.coe_ne_bot _,
      fun z y v hv _ _ ↦ heval z y v hv⟩⟩
  have hNonPointed : ∃ q₀ : ConeBellmanDual E2 E2,
      q₀ ∈ costToGoCone witnessU witnessV μ ∧ -q₀ ∈ costToGoCone witnessU witnessV μ ∧ q₀ ≠ 0 := by
    let q₀ : ConeBellmanDual E2 E2 := mkBellman 0 (!₂[1, 0]) (!₂[-1, 0])
    have hq₀_eq : ∀ (y : ℕ → E2) (t : ℕ),
        inner ℝ q₀ (mkBellman (trajectorySum μ y t) (y t) (μ t fun k ↦ y k)) = 0 := by
      intro y t
      simp only [q₀, inner_mkBellman, mkBellman_fst, mkBellman_snd, mkYV_fst, mkYV_snd,
        inner_zero_left, zero_add, μ, Fin.val_last, E2, PiLp.inner_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, RCLike.conj_to_real]
      ring
    refine ⟨q₀, fun y t _ ↦ (hq₀_eq y t).le, fun y t _ ↦ by simp [inner_neg_left, hq₀_eq y t],
      fun h0 ↦ ?_⟩
    have hv := congrArg (fun q : ConeBellmanDual E2 E2 ↦ q.snd.fst.ofLp 0) h0
    norm_num [q₀] at hv
  obtain ⟨hS_sub, _, hRHS_le, hPol⟩ := coneBellman_fixedPoint_converse hSat hLin
  exact ⟨witnessU, witnessV, S, μ, hS_ne, hSat, hNotZero, hLin, hNonPointed, hS_sub, hRHS_le, hPol⟩

/-- **Sharpness counterexample off `K.polar` in Theorem 1 converse (`\label{thm:general}`)**:
even when `U` has nonempty `v`-slices, `Vcone ≠ ⊥` satisfies `Vcone ≤ U.prodLp X`, `S ≠ ⊥`,
and `μ` satisfies `SatisfiesConeCostBound U Vcone S μ`, at `(z, y, v)` with `(y, v) ∈ U` and
`(z, y, v) ∉ K.polar` (where `{ξ | mkStep y v ξ ∈ Vcone} = ∅`),
`coneBellmanRHS K U Vcone z y v = ⊥ < ⊤ = ⨆ q ∈ K, ...`. -/
theorem counterexample_general_converse_off_polar :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let X : ProperCone ℝ E1 := ProperCone.nonnegOrthant (Fin 1)
    let U : ProperCone ℝ (WithLp 2 (E1 × E1)) := X.prodLp X
    let e₁ : E1 := WithLp.toLp 2 (![1] : Fin 1 → ℝ)
    ∃ (Vcone S : ProperCone ℝ (ConeStepSpace E1 E1)),
      Vcone ≠ ⊥ ∧ Vcone ≤ U.prodLp X ∧ S ≠ ⊥ ∧
      (∀ y ∈ X, ∃ v : E1, mkYV y v ∈ U) ∧
      SatisfiesConeCostBound U Vcone S (fun _ _ ↦ 0) ∧
      let K := costToGoCone U Vcone (fun _ _ ↦ 0);
      mkYV (0 : E1) e₁ ∈ U ∧ mkBellman 0 (0 : E1) e₁ ∉ K.polar ∧
        coneBellmanRHS (K : Set _) U Vcone 0 0 e₁ = ⊥ ∧
        coneBellmanRHS (K : Set _) U Vcone 0 0 e₁ <
          ⨆ q ∈ (K : Set _), (inner ℝ q (mkBellman 0 (0 : E1) e₁) : EReal) := by
  let E1 := EuclideanSpace ℝ (Fin 1)
  let X : ProperCone ℝ E1 := ProperCone.nonnegOrthant (Fin 1)
  let U : ProperCone ℝ (WithLp 2 (E1 × E1)) := X.prodLp X
  let e₁ : E1 := WithLp.toLp 2 (![1] : Fin 1 → ℝ)
  let Vcone : ProperCone ℝ (ConeStepSpace E1 E1) :=
    { carrier := {w | w.fst.fst ∈ X ∧ w.fst.snd = 0 ∧ w.snd ∈ X}
      add_mem' := fun ha hb ↦
        ⟨X.add_mem ha.1 hb.1, by simp [ha.2.1, hb.2.1], X.add_mem ha.2.2 hb.2.2⟩
      zero_mem' := ⟨X.zero_mem, rfl, X.zero_mem⟩
      smul_mem' := fun c {a} ha ↦
        ⟨X.smul_mem ha.1 c.2, by simp [WithLp.smul_fst, WithLp.smul_snd, ha.2.1],
          X.smul_mem ha.2.2 c.2⟩
      isClosed' := by
        let pF : ConeStepSpace E1 E1 →L[ℝ] WithLp 2 (E1 × E1) := WithLp.fstL 2 ℝ _ _
        let pS : ConeStepSpace E1 E1 →L[ℝ] E1 := WithLp.sndL 2 ℝ _ _
        let qF : WithLp 2 (E1 × E1) →L[ℝ] E1 := WithLp.fstL 2 ℝ E1 E1
        let qS : WithLp 2 (E1 × E1) →L[ℝ] E1 := WithLp.sndL 2 ℝ E1 E1
        have h : {w : ConeStepSpace E1 E1 | w.fst.fst ∈ X ∧ w.fst.snd = 0 ∧ w.snd ∈ X} =
            (qF.comp pF ⁻¹' (X : Set E1)) ∩ (qS.comp pF ⁻¹' {0}) ∩ (pS ⁻¹' (X : Set E1)) := by
          ext w; simp [pF, pS, qF, qS, and_assoc]
        rw [h]
        exact ((X.isClosed.preimage (qF.comp pF).continuous).inter
          (isClosed_singleton.preimage (qS.comp pF).continuous)).inter
          (X.isClosed.preimage pS.continuous) }
  have hV_ne : Vcone ≠ ⊥ := fun hbot ↦ by
    have hm : mkStep e₁ 0 0 ∈ (⊥ : ProperCone ℝ (ConeStepSpace E1 E1)) :=
      hbot ▸ ⟨fun i ↦ by fin_cases i; norm_num [e₁], rfl, X.zero_mem⟩
    have h0 := congrArg (fun w : ConeStepSpace E1 E1 ↦ w.fst.fst.ofLp 0) hm
    norm_num [e₁] at h0
  let s₁ : ConeStepSpace E1 E1 := mkStep 0 0 (-e₁)
  have hs₁_ne : s₁ ≠ 0 := fun h0 ↦ by
    have h1 : e₁ = 0 := neg_eq_zero.mp (congrArg WithLp.snd h0)
    have hval := congrArg (fun v : E1 ↦ v.ofLp 0) h1
    norm_num [e₁] at hval
  let S : ProperCone ℝ (ConeStepSpace E1 E1) := witnessRayCone s₁ hs₁_ne
  have hS_ne : S ≠ ⊥ := fun hbot ↦ by
    have hm : s₁ ∈ (⊥ : ProperCone ℝ (ConeStepSpace E1 E1)) :=
      hbot ▸ (⟨1, zero_le_one, one_smul ℝ s₁⟩ : s₁ ∈ S)
    exact hs₁_ne hm
  have hSat : SatisfiesConeCostBound U Vcone S (fun _ _ ↦ 0) := by
    refine ⟨fun y t hpref ↦ ?_, fun y T hpref s' hs' ↦ ?_⟩
    · change mkYV (y t) 0 ∈ U
      cases t with
      | zero => rw [hpref.1]; exact U.zero_mem
      | succ k =>
        exact ProperCone.mem_prodLp_iff.mpr ⟨(hpref.2 k (Nat.lt_succ_self k)).2.2.2, X.zero_mem⟩
    · obtain ⟨c, hc, rfl⟩ := hs'
      rw [inner_smul_left, RCLike.conj_to_real]
      refine mul_nonpos_of_nonneg_of_nonpos hc ?_
      rw [inner_trajectorySum]
      refine Finset.sum_nonpos fun k hk ↦ ?_
      have hX : y (k + 1) ∈ X := (hpref.2 k (Finset.mem_range.mp hk)).2.2.2
      have hy0 : 0 ≤ (y (k + 1)).ofLp 0 := hX 0
      simp only [s₁, inner_mkStep, mkStep_fst, mkStep_snd, mkYV_fst, mkYV_snd,
        inner_zero_left, zero_add, inner_neg_left, E1, PiLp.inner_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, e₁,
        RCLike.inner_apply, RCLike.conj_to_real]
      norm_num
      exact hy0
  refine ⟨Vcone, S, hV_ne, fun w hw ↦ ProperCone.mem_prodLp_iff.mpr ⟨ProperCone.mem_prodLp_iff.mpr
    ⟨hw.1, by rw [hw.2.1]; exact X.zero_mem⟩, hw.2.2⟩, hS_ne,
    fun y hy ↦ ⟨0, ProperCone.mem_prodLp_iff.mpr ⟨hy, X.zero_mem⟩⟩, hSat, ?_⟩
  have h01_U : mkYV (0 : E1) e₁ ∈ U :=
    ProperCone.mem_prodLp_iff.mpr ⟨X.zero_mem, fun i ↦ by fin_cases i; norm_num [e₁]⟩
  let q₁ : ConeBellmanDual E1 E1 := mkBellman 0 0 e₁
  have hq₁_K : q₁ ∈ costToGoCone U Vcone (fun _ _ ↦ 0) := fun y t _ ↦ by simp [q₁]
  have hnotin : mkBellman 0 (0 : E1) e₁ ∉ (costToGoCone U Vcone (fun _ _ ↦ 0)).polar := by
    rw [ProperCone.mem_polar_iff]; push Not; refine ⟨q₁, hq₁_K, ?_⟩
    simp only [q₁, inner_mkBellman, mkBellman_fst, mkBellman_snd, inner_zero_left, zero_add,
      E1, e₁, PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      RCLike.inner_apply, RCLike.conj_to_real]
    norm_num
  have hRHS_bot : coneBellmanRHS (costToGoCone U Vcone (fun _ _ ↦ 0) : Set _) U Vcone 0 0 e₁ =
      ⊥ := by
    rw [coneBellmanRHS_eq_iSup_singleBackup, iSup_eq_bot]
    intro q; rw [iSup_eq_bot]; intro _; rw [coneBellmanSingleBackup_apply, iSup_eq_bot]
    intro ξ; rw [iSup_eq_bot]; intro hξ; exfalso
    have h1 : e₁ = 0 := hξ.2.1
    have h0 := congrArg (fun v : E1 ↦ v.ofLp 0) h1; norm_num [e₁] at h0
  refine ⟨h01_U, hnotin, hRHS_bot, ?_⟩
  rw [hRHS_bot]; refine lt_of_lt_of_le (EReal.bot_lt_coe 0) (le_iSup₂_of_le q₁ hq₁_K ?_)
  simp only [q₁, inner_mkBellman, mkBellman_fst, mkBellman_snd, inner_zero_left, zero_add,
    E1, e₁, PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    RCLike.inner_apply, RCLike.conj_to_real]
  norm_num

end ConcreteWitness

end Papers.arxiv_2511_22758
