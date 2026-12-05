module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Thomsen, "On the future cover of a
   sofic shift", arXiv:2512.01368, https://arxiv.org/abs/2512.01368v4. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01368.FutureCover

/-!
# Non-Factoring Right-Resolving Presentations (§3.2 Sharpness Witness)

Sharpness witness for compiled `Prop \label{18-11-25a}` (`futurecover3.tex:1305`) in §3.2 of
Klaus Thomsen, *On the future cover of a sofic shift* (`arXiv:2512.01368` `v4`), under standard
Lean axioms, showing that the regularity hypothesis (`Subshift.IsRegularCode`) cannot be dropped
for arbitrary essential right-resolving SFT presentations:

* `exNonFactorRRGraph`: essential right-resolving `4`-vertex, `11`-edge labeled graph over
  `Fin 5`.
* `exists_rightResolving_not_factor_through_futureCover`: proof that `exNonFactorRRGraph.labelMap`
  does not factor through `futureCoverLabelMap exNonFactorRRGraph.presentedShift` via any
  continuous shift-commuting map (and in particular via no sliding block code), demonstrating
  sharpness of `Subshift.IsRegularCode` in `Prop \label{18-11-25a}`.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_01368

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

section NonFactoringExamples

/-- Essential right-resolving `4`-vertex, `11`-edge labeled graph over `Fin 5` whose label map
genuinely does not factor through the future cover of its presented shift. -/
def exNonFactorRRGraph : LabeledGraph (Fin 4) (Fin 11) (Fin 5) where
  src := fun | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 1
             | 6 => 2 | 7 => 2 | 8 => 2 | 9 => 3 | 10 => 3
  tgt := fun | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 1
             | 6 => 2 | 7 => 0 | 8 => 2 | 9 => 3 | 10 => 3
  label := fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 0 | 5 => 3
               | 6 => 0 | 7 => 1 | 8 => 4 | 9 => 0 | 10 => 1
theorem exNonFactorRRGraph_def : exNonFactorRRGraph =
    ⟨fun | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 1
         | 6 => 2 | 7 => 2 | 8 => 2 | 9 => 3 | 10 => 3,
     fun | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 1
         | 6 => 2 | 7 => 0 | 8 => 2 | 9 => 3 | 10 => 3,
     fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 0 | 5 => 3
         | 6 => 0 | 7 => 1 | 8 => 4 | 9 => 0 | 10 => 1⟩ := by rfl
@[simp, grind =] theorem exNonFactorRRGraph_src (e : Fin 11) :
    exNonFactorRRGraph.src e = match e with
      | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 1
      | 6 => 2 | 7 => 2 | 8 => 2 | 9 => 3 | 10 => 3 := by rfl
@[simp, grind =] theorem exNonFactorRRGraph_tgt (e : Fin 11) :
    exNonFactorRRGraph.tgt e = match e with
      | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 1
      | 6 => 2 | 7 => 0 | 8 => 2 | 9 => 3 | 10 => 3 := by rfl
@[simp, grind =] theorem exNonFactorRRGraph_label (e : Fin 11) :
    exNonFactorRRGraph.label e = match e with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 0 | 5 => 3
      | 6 => 0 | 7 => 1 | 8 => 4 | 9 => 0 | 10 => 1 := by rfl

theorem exNonFactorRRGraph_isEssential : exNonFactorRRGraph.IsEssential :=
  LabeledGraph.isEssential_iff.mpr
    ⟨LabeledGraph.hasNoSinks_iff.mpr fun v ↦
       ⟨match v with | 0 => 0 | 1 => 3 | 2 => 6 | 3 => 9, by fin_cases v <;> rfl⟩,
     LabeledGraph.hasNoSources_iff.mpr fun v ↦
       ⟨match v with | 0 => 0 | 1 => 3 | 2 => 6 | 3 => 9, by fin_cases v <;> rfl⟩⟩

theorem exNonFactorRRGraph_isRightResolving : exNonFactorRRGraph.IsRightResolving :=
  LabeledGraph.isRightResolving_iff.mpr (by decide)

private def nfStepEdge : Fin 4 → Fin 5 → Fin 11
  | 0, 0 => 0 | 0, _ => 1 | 1, 0 => 4 | 1, _ => 3
  | 2, 0 => 6 | 2, _ => 7 | 3, 0 => 9 | 3, _ => 10

private theorem nfStepEdge_spec (v : Fin 4) (a : Fin 5) (hv : v ≠ 3) (ha : a = 0 ∨ a = 1) :
    exNonFactorRRGraph.src (nfStepEdge v a) = v ∧
      exNonFactorRRGraph.tgt (nfStepEdge v a) ≠ 3 ∧
      exNonFactorRRGraph.label (nfStepEdge v a) = a := by decide +revert

private theorem exNonFactorRRGraph_exists_nonThree_presentation {y : ℤ → Fin 5}
    (hy : y ∈ exNonFactorRRGraph.presentedShift) :
    ∃ x ∈ exNonFactorRRGraph.edgeShift,
      oneBlockCode exNonFactorRRGraph.label x = y ∧
      ∀ i : ℤ, exNonFactorRRGraph.src (x i) ≠ 3 := by
  obtain ⟨x₀, hx₀, rfl⟩ := LabeledGraph.mem_presentedShift_iff.mp hy
  have hstep_eq : ∀ i : ℤ, exNonFactorRRGraph.src (x₀ i) = 3 ↔
      exNonFactorRRGraph.src (x₀ (i + 1)) = 3 := fun i ↦ by
    have ha := LabeledGraph.mem_edgeShift_iff.mp hx₀ i
    revert ha; generalize x₀ i = e₁; generalize x₀ (i + 1) = e₂; decide +revert
  have hconst : ∀ i : ℤ, exNonFactorRRGraph.src (x₀ i) = 3 ↔
      exNonFactorRRGraph.src (x₀ 0) = 3 := fun i ↦ by
    induction i using Int.induction_on with
    | zero => exact Iff.rfl
    | succ m ih => exact (hstep_eq _).symm.trans ih
    | pred m ih =>
      have h := hstep_eq (-(m : ℤ) - 1)
      rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by omega] at h; exact h.trans ih
  by_cases h3 : exNonFactorRRGraph.src (x₀ 0) = 3
  · have h01 : ∀ i : ℤ, exNonFactorRRGraph.label (x₀ i) = 0 ∨
        exNonFactorRRGraph.label (x₀ i) = 1 := fun i ↦ by
      have h := (hconst i).mpr h3; revert h; generalize x₀ i = e; decide +revert
    let vSeq (n : ℕ) : ℕ → Fin 4 := fun k ↦ Nat.recOn k 0 fun m v ↦
      exNonFactorRRGraph.tgt (nfStepEdge v (exNonFactorRRGraph.label (x₀ (-(n : ℤ) + (m : ℤ)))))
    have hvSeq_ne3 (n : ℕ) : ∀ k : ℕ, vSeq n k ≠ 3 := fun k ↦ by
      induction k with
      | zero => dsimp [vSeq]; decide
      | succ m ih => exact (nfStepEdge_spec _ _ ih (h01 _)).2.1
    let z (n : ℕ) : ℤ → Fin 11 := fun i ↦
      if i < -(n : ℤ) then 0
      else nfStepEdge (vSeq n (i + (n : ℤ)).toNat) (exNonFactorRRGraph.label (x₀ i))
    have hz_mem (n : ℕ) : z n ∈ exNonFactorRRGraph.edgeShift :=
      LabeledGraph.mem_edgeShift_iff.mpr fun i ↦ by
        dsimp only [z]; split_ifs with hi hi1 hi1
        · rfl
        · have heq : i + 1 = -(n : ℤ) := by omega
          rw [heq, neg_add_cancel, Int.toNat_zero]
          exact (nfStepEdge_spec 0 _ (by decide) (h01 _)).1.symm
        · omega
        · rw [show (i + 1 + (n : ℤ)).toNat = (i + (n : ℤ)).toNat + 1 by omega,
            (nfStepEdge_spec (vSeq n ((i + (n : ℤ)).toNat + 1)) _
              (hvSeq_ne3 n ((i + (n : ℤ)).toNat + 1)) (h01 _)).1]
          dsimp only [vSeq]; rw [show -(n : ℤ) + ((i + (n : ℤ)).toNat : ℤ) = i by omega]
    obtain ⟨x, _, hx_cl⟩ := isCompact_univ.exists_clusterPt (f := map z atTop) (by simp)
    have hcl_mem : ∀ {s : Set (ℤ → Fin 11)}, IsClosed s →
        (∀ᶠ n in atTop, z n ∈ s) → x ∈ s := fun {s} hs hfreq ↦
      hs.closure_eq ▸ mem_closure_iff_clusterPt.mpr (hx_cl.mono (le_principal_iff.mpr hfreq))
    refine ⟨x, hcl_mem exNonFactorRRGraph.edgeShift.isClosed (Eventually.of_forall hz_mem),
      funext fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [oneBlockCode_apply, oneBlockCode_apply]
      exact hcl_mem
        (isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply i)) continuous_const)
        (eventually_atTop.mpr ⟨(-i).toNat, fun n hn ↦ by
          simp only [mem_ofPred_eq, Function.comp_apply, z, show ¬ i < -(n : ℤ) by omega,
            ↓reduceIte]
          exact (nfStepEdge_spec _ _ (hvSeq_ne3 n _) (h01 _)).2.2⟩)
    · exact hcl_mem
        ((isClosed_discrete {v : Fin 4 | v ≠ 3}).preimage
          (continuous_of_discreteTopology.comp (continuous_apply i)))
        (Eventually.of_forall fun n ↦ by
          simp only [mem_preimage, Function.comp_apply, mem_ofPred_eq, z]; split_ifs
          · decide
          · rw [(nfStepEdge_spec _ _ (hvSeq_ne3 n _) (h01 _)).1]; exact hvSeq_ne3 n _)
  · exact ⟨x₀, hx₀, rfl, fun i hi ↦ h3 ((hconst i).mp hi)⟩

private theorem exNonFactorRRGraph_futureCoverVertex_contains_const
    (D : FutureCoverVertex (exNonFactorRRGraph.presentedShift : Set (ℤ → Fin 5))) :
    (fun _ : ℕ ↦ (2 : Fin 5)) ∈ D.1 ∨ (fun _ : ℕ ↦ (3 : Fin 5)) ∈ D.1 ∨
      (fun _ : ℕ ↦ (4 : Fin 5)) ∈ D.1 := by
  obtain ⟨y, hy, hDy⟩ := D.2
  obtain ⟨x, hx, rfl, hne3⟩ := exNonFactorRRGraph_exists_nonThree_presentation hy
  have hs : exNonFactorRRGraph.tgt (x (-1)) = exNonFactorRRGraph.src (x 0) := by
    simpa only [neg_add_cancel] using LabeledGraph.mem_edgeShift_iff.mp hx (-1)
  have hsub := hDy ▸ vertexFollowerSet_subset_rayFollowerSet hx hs
  have h03 : exNonFactorRRGraph.src (x 0) ≠ 3 := hne3 0
  have hloop (e : Fin 11) (v : Fin 4) (a : Fin 5) (hs : exNonFactorRRGraph.src e = v)
      (ht : exNonFactorRRGraph.tgt e = v) (hl : exNonFactorRRGraph.label e = a) :
      (fun _ : ℕ ↦ a) ∈ exNonFactorRRGraph.vertexFollowerSet v :=
    LabeledGraph.mem_vertexFollowerSet_iff.mpr
      ⟨fun _ ↦ e, LabeledGraph.mem_oneSidedShift_iff.mpr fun _ ↦ ht.trans hs.symm, hs,
       funext fun _ ↦ hl⟩
  generalize exNonFactorRRGraph.src (x 0) = v at hsub h03
  fin_cases v
  · exact Or.inl (hsub (hloop 2 0 2 rfl rfl rfl))
  · exact Or.inr (Or.inl (hsub (hloop 5 1 3 rfl rfl rfl)))
  · exact Or.inr (Or.inr (hsub (hloop 8 2 4 rfl rfl rfl)))
  · exact (h03 rfl).elim

private theorem nf_stay_zeros {x : ℤ → Fin 11} (hx : x ∈ exNonFactorRRGraph.edgeShift)
    (v₀ : Fin 4) (hv₀ : v₀ = 0 ∨ v₀ = 2) (k₀ : ℤ) (n : ℕ)
    (hstart : exNonFactorRRGraph.src (x k₀) = v₀ ∨ exNonFactorRRGraph.src (x k₀) = 3)
    (hz : ∀ j : ℕ, j < n → exNonFactorRRGraph.label (x (k₀ + (j : ℤ))) = 0) :
    exNonFactorRRGraph.src (x (k₀ + (n : ℤ))) = v₀ ∨
      exNonFactorRRGraph.src (x (k₀ + (n : ℤ))) = 3 := by
  induction n with
  | zero => simpa using hstart
  | succ m ih =>
    have ha := LabeledGraph.mem_edgeShift_iff.mp hx (k₀ + (m : ℤ))
    have hl := hz m (Nat.lt_succ_self m)
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← ha]
    have hm := ih fun j hj ↦ hz j (Nat.lt_succ_of_lt hj)
    revert hm hl; generalize x (k₀ + (m : ℤ)) = e; rcases hv₀ with rfl | rfl <;> decide +revert

private theorem exNonFactorRRGraph_word_u1_u2_forbid (M : ℕ)
    (D : FutureCoverVertex (exNonFactorRRGraph.presentedShift : Set (ℤ → Fin 5))) :
    let u₁ : List (Fin 5) := [1, 1] ++ List.replicate (M + 1) 0
    let u₂ : List (Fin 5) := [1] ++ List.replicate (M + 1) 0
    (fun _ : ℕ ↦ (2 : Fin 5)) ∉ wordSeqLeftQuotient u₁ D.1 ∧
      (fun _ : ℕ ↦ (3 : Fin 5)) ∉ wordSeqLeftQuotient u₁ D.1 ∧
      (fun _ : ℕ ↦ (4 : Fin 5)) ∉ wordSeqLeftQuotient (u₁ ++ u₂) D.1 := by
  intro u₁ u₂; obtain ⟨y, _, hDy⟩ := D.2
  have hafter_u1 : ∀ {x : ℤ → Fin 11}, x ∈ exNonFactorRRGraph.edgeShift →
      (∀ (i : ℕ) (hi : i < u₁.length), exNonFactorRRGraph.label (x (i : ℤ)) = u₁[i]) →
      exNonFactorRRGraph.src (x (u₁.length : ℤ)) = 2 ∨
        exNonFactorRRGraph.src (x (u₁.length : ℤ)) = 3 := by
    intro x hx hux
    have h0 : exNonFactorRRGraph.label (x 0) = 1 := by simpa [u₁] using hux 0 (by simp [u₁])
    have h1 : exNonFactorRRGraph.label (x 1) = 1 := by simpa [u₁] using hux 1 (by simp [u₁])
    have h2 : exNonFactorRRGraph.label (x 2) = 0 := by simpa [u₁] using hux 2 (by simp [u₁])
    have ha0 := LabeledGraph.mem_edgeShift_iff.mp hx 0
    have ha1 := LabeledGraph.mem_edgeShift_iff.mp hx 1
    have ha2 := LabeledGraph.mem_edgeShift_iff.mp hx 2
    simp only [zero_add, Int.reduceAdd] at ha0 ha1 ha2
    have h3 : exNonFactorRRGraph.src (x 3) = 2 ∨ exNonFactorRRGraph.src (x 3) = 3 := by
      rw [← ha2]; revert h0 h1 h2 ha0 ha1
      generalize x 0 = e0; generalize x 1 = e1; generalize x 2 = e2; decide +revert
    have hfin := nf_stay_zeros hx 2 (Or.inr rfl) 3 M h3 fun j hj ↦ by
      have h := hux (j + 3) (by simp [u₁]; omega)
      have hu : u₁[j + 3]'(by simp [u₁]; omega) = 0 := by
        change (1 :: 1 :: List.replicate (M + 1) 0)[j + 3]'(by simp; omega) = 0; simp
      rw [show (3 : ℤ) + (j : ℤ) = ((j + 3 : ℕ) : ℤ) by omega]; exact h.trans hu
    rwa [show (3 : ℤ) + (M : ℤ) = (u₁.length : ℤ) by simp [u₁]; omega] at hfin
  have hnot_u1 (a : Fin 5) (ha : a = 2 ∨ a = 3) :
      (fun _ : ℕ ↦ a) ∉ wordSeqLeftQuotient u₁ D.1 := fun hm ↦ by
    rw [mem_wordSeqLeftQuotient_iff, ← hDy, mem_rayFollowerSet_iff] at hm
    obtain ⟨z, hz, _, hzpos⟩ := hm; obtain ⟨x, hx, rfl⟩ := LabeledGraph.mem_presentedShift_iff.mp hz
    have hv := hafter_u1 hx fun i hi ↦ by
      have h := hzpos i; rw [oneBlockCode_apply, PiNat.prependWord_apply_of_lt hi] at h; exact h
    have hl : exNonFactorRRGraph.label (x (u₁.length : ℤ)) = a := by
      have h := hzpos u₁.length; rw [oneBlockCode_apply, PiNat.prependWord_apply_length] at h
      exact h
    revert hv hl; generalize x (u₁.length : ℤ) = e; rcases ha with rfl | rfl <;> decide +revert
  refine ⟨hnot_u1 2 (Or.inl rfl), hnot_u1 3 (Or.inr rfl), fun hm ↦ ?_⟩
  rw [mem_wordSeqLeftQuotient_iff, ← hDy, mem_rayFollowerSet_iff] at hm
  obtain ⟨z, hz, _, hzpos⟩ := hm; obtain ⟨x, hx, rfl⟩ := LabeledGraph.mem_presentedShift_iff.mp hz
  have hv1 := hafter_u1 hx fun i hi ↦ by
    have h := hzpos i
    rw [oneBlockCode_apply, PiNat.prependWord_apply_of_lt (lt_of_lt_of_le hi (by simp)),
      List.getElem_append_left hi] at h; exact h
  have hl_next : exNonFactorRRGraph.label (x (u₁.length : ℤ)) = 1 := by
    have h := hzpos u₁.length
    rw [oneBlockCode_apply, PiNat.prependWord_apply_of_lt (by simp [u₂]),
      List.getElem_append_right le_rfl] at h; simpa [u₂] using h
  have hv2 : exNonFactorRRGraph.src (x ((u₁.length : ℤ) + 1)) = 0 ∨
      exNonFactorRRGraph.src (x ((u₁.length : ℤ) + 1)) = 3 := by
    rw [← LabeledGraph.mem_edgeShift_iff.mp hx (u₁.length : ℤ)]
    revert hv1 hl_next; generalize x (u₁.length : ℤ) = e; decide +revert
  have hv_end := nf_stay_zeros hx 0 (Or.inl rfl) ((u₁.length : ℤ) + 1) (M + 1) hv2 fun j hj ↦ by
    have h := hzpos (u₁.length + (j + 1))
    rw [oneBlockCode_apply, PiNat.prependWord_apply_of_lt (by simp [u₂]; omega),
      List.getElem_append_right (by omega)] at h
    have hu : u₂[u₁.length + (j + 1) - u₁.length]'(by simp [u₂]; omega) = 0 := by
      simp only [u₂, Nat.add_sub_cancel_left]
      change (1 :: List.replicate (M + 1) 0)[j + 1]'(by simp; omega) = 0; simp
    rw [show (u₁.length : ℤ) + 1 + (j : ℤ) = ((u₁.length + (j + 1) : ℕ) : ℤ) by omega]
    exact h.trans hu
  rw [show (u₁.length : ℤ) + 1 + ((M + 1 : ℕ) : ℤ) = ((u₁ ++ u₂).length : ℤ) by
    simp [u₂]; omega] at hv_end
  have hl4 : exNonFactorRRGraph.label (x ((u₁ ++ u₂).length : ℤ)) = 4 := by
    have h := hzpos (u₁ ++ u₂).length
    rw [oneBlockCode_apply, PiNat.prependWord_apply_length] at h; exact h
  revert hv_end hl4; generalize x ((u₁ ++ u₂).length : ℤ) = e; decide +revert

/-- Explicit §3.2 non-factoring witness around `Prop \label{18-11-25a}`: there exists an
essential right-resolving labeled graph (`exNonFactorRRGraph`) whose label map does not factor
through the future cover of its presented shift via any continuous shift-commuting map (and in
particular via no sliding block code). -/
theorem exists_rightResolving_not_factor_through_futureCover :
    exNonFactorRRGraph.IsEssential ∧ exNonFactorRRGraph.IsRightResolving ∧
      ∀ ρ : exNonFactorRRGraph.edgeShift →
        (futureCoverGraph (exNonFactorRRGraph.presentedShift : Set (ℤ → Fin 5))).edgeShift,
        Continuous ρ →
        (∀ x : exNonFactorRRGraph.edgeShift,
          ρ (exNonFactorRRGraph.edgeShift.restrictShift 1 x) =
            (futureCoverGraph (exNonFactorRRGraph.presentedShift :
              Set (ℤ → Fin 5))).edgeShift.restrictShift 1 (ρ x)) →
        (∀ x : exNonFactorRRGraph.edgeShift,
          (futureCoverLabelMap exNonFactorRRGraph.presentedShift (ρ x) : ℤ → Fin 5) =
            (exNonFactorRRGraph.labelMap x : ℤ → Fin 5)) → False := by
  refine ⟨exNonFactorRRGraph_isEssential, exNonFactorRRGraph_isRightResolving,
    fun ρ hcont hshift hlbl ↦ ?_⟩
  let Y := exNonFactorRRGraph.presentedShift
  let K := futureCoverGraph (Y : Set (ℤ → Fin 5))
  have hshift_all : ∀ (k : ℤ) (x : exNonFactorRRGraph.edgeShift),
      ρ (exNonFactorRRGraph.edgeShift.restrictShift k x) = K.edgeShift.restrictShift k (ρ x) := by
    have hadd {B : Type} [TopologicalSpace B] {S : Subshift B ℤ} (a b : ℤ) (z : S) :
        S.restrictShift (a + b) z = S.restrictShift a (S.restrictShift b z) :=
      Subtype.ext <| funext fun i ↦ by
        simp [Subshift.coe_restrictShift, shift_apply, show a + b + i = b + (a + i) by omega]
    intro k; induction k using Int.induction_on with
    | zero => intro x; simp [Subshift.restrictShift_zero]
    | succ m ih => intro x; rw [add_comm (m : ℤ) 1, hadd 1 (m : ℤ), hshift, ih, ← hadd 1 (m : ℤ)]
    | pred m ih =>
      intro x
      have h2 : K.edgeShift.restrictShift 1
          (ρ (exNonFactorRRGraph.edgeShift.restrictShift (-(m : ℤ) - 1) x)) =
          K.edgeShift.restrictShift (-(m : ℤ)) (ρ x) := by
        rw [← hshift, ← hadd 1 (-(m : ℤ) - 1),
          show (1 : ℤ) + (-(m : ℤ) - 1) = -(m : ℤ) by omega, ih]
      exact Subtype.ext <| funext fun i ↦ by
        simpa [Subshift.coe_restrictShift, shift_apply, show (1 : ℤ) + (i - 1) = i by omega,
          show -(m : ℤ) + (i - 1) = -(m : ℤ) - 1 + i by omega] using
          congrArg (fun z : K.edgeShift ↦ z.1 (i - 1)) h2
  let p₀ : exNonFactorRRGraph.edgeShift :=
    ⟨fun _ ↦ 9, LabeledGraph.mem_edgeShift_iff.mpr fun _ ↦ rfl⟩
  let D : FutureCoverVertex (Y : Set (ℤ → Fin 5)) := ((ρ p₀).1 0).src
  have hstep1 (x : exNonFactorRRGraph.edgeShift) (j : ℤ) :
      ((ρ x).1 (j + 1)).src.1 =
        seqLeftQuotient (exNonFactorRRGraph.label (x.1 j)) ((ρ x).1 j).src.1 := by
    have ha : ((ρ x).1 (j + 1)).src = ((ρ x).1 j).tgt := by
      simpa [K, futureCoverGraph_src, futureCoverGraph_tgt] using
        (LabeledGraph.mem_edgeShift_iff.mp (ρ x).2 j).symm
    have hl : ((ρ x).1 j).label = exNonFactorRRGraph.label (x.1 j) := by
      simpa [coe_futureCoverLabelMap, LabeledGraph.coe_labelMap, oneBlockCode_apply] using
        congrFun (hlbl x) j
    rw [ha, ((ρ x).1 j).tgt_eq, hl]
  have hD0 : seqLeftQuotient (0 : Fin 5) D.1 = D.1 := by
    have hfix : (ρ p₀).1 1 = (ρ p₀).1 0 := by
      have hp₀ : exNonFactorRRGraph.edgeShift.restrictShift 1 p₀ = p₀ :=
        Subtype.ext (funext fun _ ↦ rfl)
      simpa [Subshift.coe_restrictShift, shift_apply] using
        congrArg (fun z : K.edgeShift ↦ z.1 0) ((hshift p₀).symm.trans (congrArg ρ hp₀))
    have h1 := hstep1 p₀ 0; simp only [zero_add, hfix] at h1; exact h1.symm
  have hnhds : {x : exNonFactorRRGraph.edgeShift | (ρ x).1 0 = (ρ p₀).1 0} ∈ 𝓝 p₀ :=
    ((isOpen_discrete {(ρ p₀).1 0}).preimage
      ((continuous_apply (0 : ℤ)).comp (continuous_subtype_val.comp hcont))).mem_nhds rfl
  rw [nhds_induced, mem_comap] at hnhds; obtain ⟨U, hU, hUsub⟩ := hnhds
  rw [nhds_pi, Filter.mem_pi] at hU; obtain ⟨S, hSfin, t, ht, htU⟩ := hU
  let M : ℕ := hSfin.toFinset.sup fun i : ℤ ↦ i.natAbs
  have hsrc_at (x : exNonFactorRRGraph.edgeShift) (j : ℤ)
      (hj : ∀ i : ℤ, -(M : ℤ) ≤ i → i ≤ (M : ℤ) → x.1 (j + i) = 9) : ((ρ x).1 j).src = D := by
    have hxU : (exNonFactorRRGraph.edgeShift.restrictShift j x).1 ∈ U := htU fun i hi ↦ by
      have hle : i.natAbs ≤ M :=
        Finset.le_sup (f := fun k : ℤ ↦ k.natAbs) (hSfin.mem_toFinset.mpr hi)
      rw [show (exNonFactorRRGraph.edgeShift.restrictShift j x).1 i = p₀.1 i by
        simpa [Subshift.coe_restrictShift, shift_apply, p₀] using hj i (by omega) (by omega)]
      exact mem_of_mem_nhds (ht i)
    have h0 : (ρ (exNonFactorRRGraph.edgeShift.restrictShift j x)).1 0 = (ρ p₀).1 0 := hUsub hxU
    rw [hshift_all j x] at h0
    exact congrArg FutureCoverEdge.src (by simpa [Subshift.coe_restrictShift, shift_apply] using h0)
  have hstep_list (x : exNonFactorRRGraph.edgeShift) (k : ℤ) (w : List (Fin 5))
      (hw : ∀ (i : ℕ) (hi : i < w.length), exNonFactorRRGraph.label (x.1 (k + (i : ℤ))) = w[i]) :
      ((ρ x).1 (k + (w.length : ℤ))).src.1 = wordSeqLeftQuotient w ((ρ x).1 k).src.1 := by
    induction w using List.reverseRecOn with
    | nil => simp [wordSeqLeftQuotient_nil]
    | append_singleton u a ih =>
      rw [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one, ← add_assoc,
        hstep1, show exNonFactorRRGraph.label (x.1 (k + (u.length : ℤ))) = a by
          simpa using hw u.length (by simp),
        ih fun i hi ↦ by
          have h := hw i (by simp; omega); rwa [List.getElem_append_left hi] at h,
        wordSeqLeftQuotient_append, wordSeqLeftQuotient_singleton]
  have hfix_word (r : ℕ) :
      wordSeqLeftQuotient (List.replicate r 1 ++ List.replicate (M + 1) 0) D.1 = D.1 := by
    let u := List.replicate r (1 : Fin 5) ++ List.replicate (M + 1) 0
    have hu_len : u.length = r + (M + 1) := by simp [u]
    let x : exNonFactorRRGraph.edgeShift :=
      ⟨fun i ↦ if 0 ≤ i ∧ i < (r : ℤ) then 10 else 9,
       LabeledGraph.mem_edgeShift_iff.mpr fun i ↦ by split_ifs <;> rfl⟩
    have hpre : ((ρ x).1 0).src.1 = D.1 := by
      have h0 := hsrc_at x (-(M + 1 : ℤ)) fun i _ hi2 ↦ by
        dsimp only [x]; split_ifs <;> first | rfl | omega
      have hst : ∀ n ≤ M + 1, ((ρ x).1 (-(M + 1 : ℤ) + (n : ℤ))).src.1 = D.1 := fun n ↦ by
        induction n with
        | zero => intro _; simpa using congrArg Subtype.val h0
        | succ m ih =>
          intro hm; rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hstep1, ih (by omega),
            show x.1 (-(M + 1 : ℤ) + (m : ℤ)) = 9 by
              dsimp only [x]; split_ifs <;> first | rfl | omega]
          exact hD0
      simpa using hst (M + 1) le_rfl
    have hpost := hsrc_at x (u.length : ℤ) fun i hi1 _ ↦ by
      rw [hu_len]; dsimp only [x]; split_ifs <;> first | rfl | omega
    have hst := hstep_list x 0 u fun i hi ↦ by
      rw [zero_add]
      by_cases hir : i < r
      · rw [show x.1 (i : ℤ) = 10 by dsimp only [x]; split_ifs <;> first | rfl | omega,
          List.getElem_append_left (by simp [hir])]; simp
      · rw [show x.1 (i : ℤ) = 9 by dsimp only [x]; split_ifs <;> first | rfl | omega,
          List.getElem_append_right (by simp; omega)]; simp
    rw [zero_add, hpost, hpre] at hst; exact hst.symm
  have hDu₁ : wordSeqLeftQuotient ([1, 1] ++ List.replicate (M + 1) 0) D.1 = D.1 := hfix_word 2
  have hDu₂ : wordSeqLeftQuotient ([1] ++ List.replicate (M + 1) 0) D.1 = D.1 := hfix_word 1
  have hDu₁₂ : wordSeqLeftQuotient (([1, 1] ++ List.replicate (M + 1) 0) ++
      ([1] ++ List.replicate (M + 1) 0)) D.1 = D.1 := by
    rw [wordSeqLeftQuotient_append, hDu₁, hDu₂]
  obtain ⟨hn2, hn3, hn4⟩ := exNonFactorRRGraph_word_u1_u2_forbid M D
  rw [hDu₁] at hn2 hn3; rw [hDu₁₂] at hn4
  rcases exNonFactorRRGraph_futureCoverVertex_contains_const D with h | h | h
  · exact hn2 h
  · exact hn3 h
  · exact hn4 h

end NonFactoringExamples

end Papers.arxiv_2512_01368
