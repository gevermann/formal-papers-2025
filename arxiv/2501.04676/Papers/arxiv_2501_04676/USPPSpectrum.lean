module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Claudio A. Gallegos,
   Néstor Jara, "Discrete $\mu$-dichotomy spectrum: beyond uniformity and new insights",
   arXiv:2501.04676v1, https://arxiv.org/abs/2501.04676. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04676.SlowSpectrum

/-!
# Spectral Decomposition for Slow Nonuniform $\mu$-Dichotomy with $\mathrm{UPP}$

Formalizes Subsection 3.2 of `arXiv:2501.04676v1` under the system-level weighted USPP property
`HasWeightedUSPP μ A`:

- **Lemma 3.13**: equal dimension-map values `uppDimMap μ A γ = uppDimMap μ A ζ` on
  $\rho_{\mathrm{sN}\mu\mathrm{D}}^{\mathrm{UPP}}(A)$ imply equality of unique invariant projectors.
- **Lemma 3.14**: equal `sNμD` projectors on
  $\rho_{\mathrm{sN}\mu\mathrm{D}}^{\mathrm{UPP}}(A)$ imply equality of spectral gaps.
- **Theorem 3.15**: the **Spectral Theorem for $\mathrm{sN}\mu\mathrm{D}$ verifying
  $\mathrm{UPP}$**, decomposing $\Sigma_{\mathrm{sN}\mu\mathrm{D}}^{\mathrm{UPP}}(A)$ into at most
  $d$ pairwise disjoint, strictly ordered nonempty intervals (`Set.OrdConnected`), together with
  items `(i)`–`(iii)`.

## Main declarations

- `Papers.arxiv_2501_04676.eq_proj_of_uppDimMap_eq`
- `Papers.arxiv_2501_04676.connectedComponentIn_uppSNmuResolvent_eq_of_proj_eq`
- `Papers.arxiv_2501_04676.spectral_theorem_uppSNmuD`

## Source correspondence

Corresponds to `Newintroresumida.tex` (`arXiv:2501.04676v1`),
Subsection 3.2 (`\label{713}`, and `\label{772}`).
-/

public section

namespace Papers.arxiv_2501_04676

open Function
open scoped Matrix.Norms.L2Operator

private lemma toEuclideanLin_mul_apply_uspp {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (M * N) v =
      Matrix.toEuclideanLin M (Matrix.toEuclideanLin N v) := by
  rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
    ← Matrix.toEuclideanCLM_apply, map_mul, mul_apply_eq_comp]

private lemma toEuclideanLin_one_apply_uspp {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) v = v := by
  rw [← Matrix.toEuclideanCLM_apply, map_one, one_apply_eq_self]

/-- **Lemma 3.13**: under `HasWeightedUSPP μ A`, if `γ, ζ ∈ ρ_sNμD^UPP(A)` have
equal dimension `uppDimMap μ A γ = uppDimMap μ A ζ`, then their unique `sNμD` projectors coincide.
-/
theorem eq_proj_of_uppDimMap_eq {d : ℕ} {μ : DiscreteGrowthRate}
    {A P Q : ℤ → Matrix (Fin d) (Fin d) ℝ} (hUSPP : HasWeightedUSPP μ A)
    (γ ζ : uppSNmuResolvent μ A) (hdim : uppDimMap μ A γ = uppDimMap μ A ζ)
    (hP : AdmitsSNMuDProj μ (weightedSystem μ γ.1 A) P)
    (hQ : AdmitsSNMuDProj μ (weightedSystem μ ζ.1 A) Q) :
    P = Q := by
  have haux : ∀ (u v : uppSNmuResolvent μ A) (Pu Pv : ℤ → Matrix (Fin d) (Fin d) ℝ),
      u.1 ≤ v.1 → uppDimMap μ A u = uppDimMap μ A v →
      AdmitsSNMuDProj μ (weightedSystem μ u.1 A) Pu →
      AdmitsSNMuDProj μ (weightedSystem μ v.1 A) Pv → Pu = Pv := by
    intro u v Pu Pv huv hduv hPu hPv
    obtain ⟨hIm_u, hKer_u⟩ := hUSPP.im_and_ker u.2 hPu
    obtain ⟨hIm_v, hKer_v⟩ := hUSPP.im_and_ker v.2 hPv
    ext n : 1
    refine Matrix.toEuclideanLin.injective (LinearMap.ext fun ξ ↦ ?_)
    have hrng_le : LinearMap.range (Matrix.toEuclideanLin (Pu n)) ≤
        LinearMap.range (Matrix.toEuclideanLin (Pv n)) := by
      intro w hw
      rw [← mem_projectorImageManifold_iff, hIm_u] at hw
      have hw' := stableManifold_weightedSystem_mono huv hw
      rwa [← hIm_v, mem_projectorImageManifold_iff] at hw'
    have hker_le : LinearMap.ker (Matrix.toEuclideanLin (Pv n)) ≤
        LinearMap.ker (Matrix.toEuclideanLin (Pu n)) := by
      intro w hw
      rw [← mem_projectorKerManifold_iff, hKer_v] at hw
      have hw' := unstableManifold_weightedSystem_anti huv hw
      rwa [← hKer_u, mem_projectorKerManifold_iff] at hw'
    have hrk_eq : Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin (Pu n))) =
        Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin (Pv n))) := by
      rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
        ← Matrix.rank_eq_finrank_range_toEuclideanLin,
        ← uppDimMap_eq_rank u hPu n, ← uppDimMap_eq_rank v hPv n, hduv]
    have hrng_eq : LinearMap.range (Matrix.toEuclideanLin (Pu n)) =
        LinearMap.range (Matrix.toEuclideanLin (Pv n)) :=
      Submodule.eq_of_le_of_finrank_eq hrng_le hrk_eq
    have hker_rk_eq : Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (Pv n))) =
        Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin (Pu n))) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin (Pu n))
      have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin (Pv n))
      omega
    have hker_eq : LinearMap.ker (Matrix.toEuclideanLin (Pv n)) =
        LinearMap.ker (Matrix.toEuclideanLin (Pu n)) :=
      Submodule.eq_of_le_of_finrank_eq hker_le hker_rk_eq
    have h1_mem : Matrix.toEuclideanLin (Pu n) ξ ∈
        LinearMap.range (Matrix.toEuclideanLin (Pv n)) := by
      rw [← hrng_eq]
      exact LinearMap.mem_range_self _ ξ
    rcases h1_mem with ⟨w, hw⟩
    have hPv_Pu : Matrix.toEuclideanLin (Pv n) (Matrix.toEuclideanLin (Pu n) ξ) =
        Matrix.toEuclideanLin (Pu n) ξ := by
      rw [← hw, ← toEuclideanLin_mul_apply_uspp, hPv.isInvariantProjector.idem n]
    have h2_mem : ξ - Matrix.toEuclideanLin (Pu n) ξ ∈
        LinearMap.ker (Matrix.toEuclideanLin (Pv n)) := by
      rw [hker_eq, LinearMap.mem_ker, map_sub, ← toEuclideanLin_mul_apply_uspp,
        hPu.isInvariantProjector.idem n, sub_self]
    rw [LinearMap.mem_ker, map_sub, hPv_Pu, sub_eq_zero] at h2_mem
    exact h2_mem.symm
  rcases le_total γ.1 ζ.1 with hle | hge
  · exact haux γ ζ P Q hle hdim hP hQ
  · exact (haux ζ γ Q P hge hdim.symm hQ hP).symm

/-- **Lemma 3.14**: under `HasWeightedUSPP μ A`, if `γ, ζ ∈ ρ_sNμD^UPP(A)` share
the same `sNμD` projector `P`, then they lie in the same spectral gap of `ρ_sNμD^UPP(A)`. -/
theorem connectedComponentIn_uppSNmuResolvent_eq_of_proj_eq {d : ℕ} {μ : DiscreteGrowthRate}
    {A P : ℤ → Matrix (Fin d) (Fin d) ℝ} (hUSPP : HasWeightedUSPP μ A)
    {γ ζ : ℝ} (hγ : γ ∈ uppSNmuResolvent μ A) (hζ : ζ ∈ uppSNmuResolvent μ A)
    (hPγ : AdmitsSNMuDProj μ (weightedSystem μ γ A) P)
    (hPζ : AdmitsSNMuDProj μ (weightedSystem μ ζ A) P) :
    connectedComponentIn (uppSNmuResolvent μ A) γ =
      connectedComponentIn (uppSNmuResolvent μ A) ζ := by
  have hIcc : ∀ {u v : ℝ}, u ∈ uppSNmuResolvent μ A → v ∈ uppSNmuResolvent μ A →
      AdmitsSNMuDProj μ (weightedSystem μ u A) P →
      AdmitsSNMuDProj μ (weightedSystem μ v A) P →
      ∀ η ∈ Set.Icc u v, η ∈ uppSNmuResolvent μ A := by
    intro u v hu hv hPu hPv η ⟨huη, hηv⟩
    have hPη : AdmitsSNMuDProj μ (weightedSystem μ η A) P :=
      (admitsProj_weightedSystem_of_Icc huη hηv).1 hPu hPv
    obtain ⟨_, hKer_u⟩ := hUSPP.im_and_ker hu hPu
    obtain ⟨hIm_v, _⟩ := hUSPP.im_and_ker hv hPv
    have hUSP_η : HasUSP (weightedSystem μ η A) := by
      rw [hasUSP_iff_whitneySum, isWhitneySum_iff]
      ext ⟨n, ξ⟩
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, Set.mem_singleton_iff]
      refine ⟨fun ⟨hmem_S, hmem_U⟩ ↦ ?_, ?_⟩
      · have hmem_Im : (n, ξ) ∈ projectorImageManifold P := by
          rw [hIm_v]
          exact stableManifold_weightedSystem_mono hηv hmem_S
        have hmem_Ker : (n, ξ) ∈ projectorKerManifold P := by
          rw [hKer_u]
          exact unstableManifold_weightedSystem_anti huη hmem_U
        rw [mem_projectorImageManifold_iff, LinearMap.mem_range] at hmem_Im
        rcases hmem_Im with ⟨w, hw⟩
        have hPx : Matrix.toEuclideanLin (P n) ξ = ξ := by
          rw [← hw, ← toEuclideanLin_mul_apply_uspp, hPη.isInvariantProjector.idem n]
        rw [mem_projectorKerManifold_iff, LinearMap.mem_ker, hPx] at hmem_Ker
        exact hmem_Ker
      · rintro rfl
        exact ⟨mem_stableManifold_iff_fwdEvol_bdd.mpr ⟨0, fun _ _ ↦ by simp⟩,
          mem_unstableManifold_iff.mpr ⟨0, isSolution_zero _, rfl,
            Metric.isBounded_range_iff.mpr ⟨0, fun _ _ ↦ by simp⟩⟩⟩
    exact mem_uppSNmuResolvent_iff.mpr ⟨admitsSNMuD_iff.mpr ⟨P, hPη⟩,
      (upp_and_splitting_of_sNmuD_of_usp hPη hUSP_η).2.2.2.2⟩
  rw [connectedComponentIn_eq_iff_Icc_subset hγ hζ]
  intro η ⟨hmin, hmax⟩
  rcases le_total γ ζ with hle | hge
  · rw [min_eq_left hle] at hmin
    rw [max_eq_right hle] at hmax
    exact hIcc hγ hζ hPγ hPζ η ⟨hmin, hmax⟩
  · rw [min_eq_right hge] at hmin
    rw [max_eq_left hge] at hmax
    exact hIcc hζ hγ hPζ hPγ η ⟨hmin, hmax⟩

/-- Finite `OrdConnected`-interval complement decomposition for `d + 1` strictly ordered
`OrdConnected` strata `H 0, ..., H d` with `H 0` downward-closed and `H d` upward-closed. -/
private lemma compl_union_ordConnected_eq_intervals {d : ℕ} [NeZero d]
    (H : Fin (d + 1) → Set ℝ)
    (hOrd : ∀ r, (H r).OrdConnected)
    (hStrict : ∀ r₁ r₂, r₁ < r₂ → ∀ x ∈ H r₁, ∀ y ∈ H r₂, x < y)
    (hLow : IsLowerSet (H 0))
    (hUp : IsUpperSet (H (Fin.last d))) :
    ∃ (m : ℕ) (_ : m ≤ d) (I : Fin m → Set ℝ),
      (∀ i : Fin m, (I i).Nonempty) ∧
      (∀ i : Fin m, (I i).OrdConnected) ∧
      (∀ i j : Fin m, i < j → ∀ u ∈ I i, ∀ v ∈ I j, u < v) ∧
      Pairwise (Disjoint on I) ∧
      (⋃ r : Fin (d + 1), H r)ᶜ = ⋃ i : Fin m, I i := by
  classical
  let R : List (Fin (d + 1)) := (List.finRange (d + 1)).filter fun r ↦ (H r).Nonempty
  have hR_mem : ∀ r : Fin (d + 1), r ∈ R ↔ (H r).Nonempty := fun r ↦ by simp [R]
  have hR_pair : R.Pairwise (· < ·) := (List.pairwise_lt_finRange (d + 1)).filter _
  by_cases hR_nil : R = []
  · have hunion_empty : (⋃ r : Fin (d + 1), H r) = ∅ := by
      rw [Set.iUnion_eq_empty]
      intro r
      by_contra hne
      have hr : r ∈ R := (hR_mem r).mpr (Set.nonempty_iff_ne_empty.mpr hne)
      rw [hR_nil] at hr
      exact List.not_mem_nil hr
    refine ⟨1, NeZero.one_le, fun _ ↦ Set.univ, fun _ ↦ ⟨0, trivial⟩,
      fun _ ↦ Set.ordConnected_univ, fun i j hij ↦ by omega,
      fun i j hij ↦ False.elim (hij (Subsingleton.elim i j)), ?_⟩
    rw [hunion_empty, Set.compl_empty]
    ext x
    simp
  · let k : ℕ := R.length
    have hk_pos : 0 < k := List.length_pos_of_ne_nil hR_nil
    let rIdx : Fin k → Fin (d + 1) := fun j ↦ R.get j
    have hrIdx_mono : StrictMono rIdx := fun i j hij ↦ List.pairwise_iff_get.mp hR_pair i j hij
    have hrIdx_ne : ∀ j : Fin k, (H (rIdx j)).Nonempty := fun j ↦
      (hR_mem (rIdx j)).mp (List.get_mem R j)
    let leftS : Set ℝ := {x : ℝ | ∀ y ∈ H (rIdx ⟨0, hk_pos⟩), x < y}
    let midS : Fin (k - 1) → Set ℝ := fun j ↦
      {x : ℝ | (∀ y ∈ H (rIdx ⟨j.1, by omega⟩), y < x) ∧
        (∀ z ∈ H (rIdx ⟨j.1 + 1, by omega⟩), x < z)}
    let rightS : Set ℝ := {x : ℝ | ∀ y ∈ H (rIdx ⟨k - 1, by omega⟩), y < x}
    let rawList : List (Set ℝ) :=
      [leftS] ++ ((List.finRange (k - 1)).map midS) ++ [rightS]
    let ivs : List (Set ℝ) := rawList.filter fun S ↦ S.Nonempty
    have hleft_not0 : leftS.Nonempty → (0 : Fin (d + 1)) ∉ R := by
      rintro ⟨x, hx⟩ h0mem
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp h0mem
      have hj0 : j = ⟨0, hk_pos⟩ := by
        by_contra hj_ne
        have hj_gt : (⟨0, hk_pos⟩ : Fin k) < j :=
          Fin.lt_def.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj_ne))
        have hlt_fin : rIdx ⟨0, hk_pos⟩ < rIdx j := hrIdx_mono hj_gt
        dsimp only [rIdx] at hlt_fin
        rw [hj] at hlt_fin
        exact Fin.not_lt_zero _ hlt_fin
      rcases hrIdx_ne ⟨0, hk_pos⟩ with ⟨y₀, hy₀⟩
      have hxy : x < y₀ := hx y₀ hy₀
      dsimp only [leftS] at hx
      dsimp only [rIdx] at hy₀ hx
      rw [← hj0, hj] at hy₀ hx
      exact lt_irrefl x (hx x (hLow hxy.le hy₀))
    have hright_notd : rightS.Nonempty → Fin.last d ∉ R := by
      rintro ⟨x, hx⟩ hdmem
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hdmem
      have hjk : j = ⟨k - 1, by omega⟩ := by
        by_contra hj_ne
        have hj_lt : j < ⟨k - 1, by omega⟩ := by
          apply Fin.lt_def.mpr
          have h1 : j.1 < k := j.2
          have h2 : j.1 ≠ k - 1 := fun hv ↦ hj_ne (Fin.ext hv)
          dsimp only
          omega
        have hlt_fin : rIdx j < rIdx ⟨k - 1, by omega⟩ := hrIdx_mono hj_lt
        dsimp only [rIdx] at hlt_fin
        rw [hj] at hlt_fin
        exact not_le_of_gt hlt_fin (Fin.le_last _)
      rcases hrIdx_ne ⟨k - 1, by omega⟩ with ⟨y₀, hy₀⟩
      have hyx : y₀ < x := hx y₀ hy₀
      dsimp only [rightS] at hx
      dsimp only [rIdx] at hy₀ hx
      rw [← hjk, hj] at hy₀ hx
      exact lt_irrefl x (hx x (hUp hyx.le hy₀))
    have hlen_le : ivs.length ≤ d := by
      have hnodupR : R.Nodup := hR_pair.imp ne_of_lt
      have hsub_inner : (R.filter fun x ↦ x ≠ 0 ∧ x ≠ Fin.last d).length ≤ d - 1 := by
        have h0d : (0 : Fin (d + 1)) ≠ Fin.last d := by
          intro h0
          have := congrArg Fin.val h0
          simp at this
          exact (NeZero.ne d) this.symm
        let Lf := R.filter fun x ↦ x ≠ 0 ∧ x ≠ Fin.last d
        have hlenLf : Lf.toFinset.card = Lf.length :=
          List.toFinset_card_of_nodup (hnodupR.filter _)
        have hsubLf : Lf.toFinset ⊆ ({0, Fin.last d} : Finset (Fin (d + 1)))ᶜ := by
          intro x hx
          simp only [Lf, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
          simp [hx.2.1, hx.2.2]
        have hfcard : (({0, Fin.last d} : Finset (Fin (d + 1)))ᶜ).card = d - 1 := by
          rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair h0d]
          have hd1 : 1 ≤ d := NeZero.one_le
          omega
        calc Lf.length = Lf.toFinset.card := hlenLf.symm
          _ ≤ (({0, Fin.last d} : Finset (Fin (d + 1)))ᶜ).card := Finset.card_le_card hsubLf
          _ = d - 1 := hfcard
      have hk_split : k ≤ (R.filter fun x ↦ x ≠ 0 ∧ x ≠ Fin.last d).length +
          (if (0 : Fin (d + 1)) ∈ R then 1 else 0) +
          (if Fin.last d ∈ R then 1 else 0) := by
        let sR : Finset (Fin (d + 1)) := R.toFinset
        have hsR_card : sR.card = k := List.toFinset_card_of_nodup hnodupR
        let sInner : Finset (Fin (d + 1)) :=
          (R.filter fun x ↦ x ≠ 0 ∧ x ≠ Fin.last d).toFinset
        have hsInner_le : sInner.card ≤ (R.filter fun x ↦ x ≠ 0 ∧ x ≠ Fin.last d).length :=
          List.toFinset_card_le _
        let s0 : Finset (Fin (d + 1)) := if (0 : Fin (d + 1)) ∈ R then {0} else ∅
        let sd : Finset (Fin (d + 1)) := if Fin.last d ∈ R then {Fin.last d} else ∅
        have hsub_s : sR ⊆ (sInner ∪ s0) ∪ sd := by
          intro x hx
          rw [List.mem_toFinset] at hx
          by_cases hx0 : x = 0
          · subst hx0
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [s0, hx]))
          · by_cases hxd : x = Fin.last d
            · subst hxd
              exact Finset.mem_union_right _ (by simp [sd, hx])
            · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
              simp [sInner, hx, hx0, hxd]
        have hcard_u : sR.card ≤ sInner.card + s0.card + sd.card := by
          calc sR.card ≤ ((sInner ∪ s0) ∪ sd).card := Finset.card_le_card hsub_s
            _ ≤ (sInner ∪ s0).card + sd.card := Finset.card_union_le _ _
            _ ≤ sInner.card + s0.card + sd.card :=
                Nat.add_le_add_right (Finset.card_union_le _ _) _
        have hs0_c : s0.card = if (0 : Fin (d + 1)) ∈ R then 1 else 0 := by
          dsimp only [s0]; split_ifs <;> simp
        have hsd_c : sd.card = if Fin.last d ∈ R then 1 else 0 := by
          dsimp only [sd]; split_ifs <;> simp
        omega
      have hl0 : (if leftS.Nonempty then 1 else 0) +
          (if (0 : Fin (d + 1)) ∈ R then 1 else 0) ≤ 1 := by
        split_ifs with h1 h2
        · exact False.elim (hleft_not0 h1 h2)
        · omega
        · omega
        · omega
      have hrd : (if rightS.Nonempty then 1 else 0) +
          (if Fin.last d ∈ R then 1 else 0) ≤ 1 := by
        split_ifs with h1 h2
        · exact False.elim (hright_notd h1 h2)
        · omega
        · omega
        · omega
      have hivs_split : ivs.length ≤ (if leftS.Nonempty then 1 else 0) + (k - 1) +
          (if rightS.Nonempty then 1 else 0) := by
        dsimp only [ivs, rawList]
        rw [List.filter_append, List.filter_append, List.length_append, List.length_append]
        have hl_c : ([leftS].filter fun S : Set ℝ ↦ S.Nonempty).length =
            if leftS.Nonempty then 1 else 0 := by split_ifs <;> simp [*]
        have hr_c : ([rightS].filter fun S : Set ℝ ↦ S.Nonempty).length =
            if rightS.Nonempty then 1 else 0 := by split_ifs <;> simp [*]
        have hm_c : (((List.finRange (k - 1)).map midS).filter
            fun S : Set ℝ ↦ S.Nonempty).length ≤ k - 1 := by
          calc (((List.finRange (k - 1)).map midS).filter _).length
              ≤ ((List.finRange (k - 1)).map midS).length := List.length_filter_le _ _
            _ = k - 1 := by simp
        rw [hl_c, hr_c]
        omega
      have hd1 : 1 ≤ d := NeZero.one_le
      omega
    have hraw_ord : ∀ S ∈ rawList, S.OrdConnected := by
      intro S hS
      simp only [rawList, List.mem_append, List.mem_singleton, List.mem_map,
        List.mem_finRange, true_and] at hS
      rcases hS with (rfl | ⟨j, rfl⟩) | rfl
      · exact Set.ordConnected_iff.mpr fun x₁ hx₁ x₂ hx₂ _ w ⟨_, hwx₂⟩ y hy ↦
          lt_of_le_of_lt hwx₂ (hx₂ y hy)
      · exact Set.ordConnected_iff.mpr fun x₁ hx₁ x₂ hx₂ _ w ⟨hx₁w, hwx₂⟩ ↦
          ⟨fun y hy ↦ lt_of_lt_of_le (hx₁.1 y hy) hx₁w,
           fun z hz ↦ lt_of_le_of_lt hwx₂ (hx₂.2 z hz)⟩
      · exact Set.ordConnected_iff.mpr fun x₁ hx₁ x₂ _ _ w ⟨hx₁w, _⟩ y hy ↦
          lt_of_lt_of_le (hx₁ y hy) hx₁w
    have hraw_pair : rawList.Pairwise (fun A B : Set ℝ ↦ ∀ u ∈ A, ∀ v ∈ B, u < v) := by
      have hmid_p : ((List.finRange (k - 1)).map midS).Pairwise
          (fun A B : Set ℝ ↦ ∀ u ∈ A, ∀ v ∈ B, u < v) := by
        rw [List.pairwise_map]
        refine (List.pairwise_lt_finRange (k - 1)).imp ?_
        intro i j hij u hu v hv
        rcases hrIdx_ne ⟨i.1 + 1, by omega⟩ with ⟨z, hz⟩
        rcases hrIdx_ne ⟨j.1, by omega⟩ with ⟨y, hy⟩
        have huz : u < z := hu.2 z hz
        rcases eq_or_lt_of_le (show i.1 + 1 ≤ j.1 by exact hij) with heq | hlt_ij
        · have hidx : (⟨i.1 + 1, by omega⟩ : Fin k) = ⟨j.1, by omega⟩ := Fin.ext heq
          rw [hidx] at hz
          exact lt_trans huz (hv.1 z hz)
        · have hzy : z < y :=
            hStrict _ _ (hrIdx_mono (Fin.lt_def.mpr hlt_ij)) z hz y hy
          exact lt_trans huz (lt_trans hzy (hv.1 y hy))
      have hLM : ∀ A ∈ ([leftS] : List (Set ℝ)),
          ∀ B ∈ (List.finRange (k - 1)).map midS, ∀ u ∈ A, ∀ v ∈ B, u < v := by
        simp only [List.mem_singleton, List.mem_map, List.mem_finRange, true_and, forall_eq]
        rintro _ ⟨j, rfl⟩ u hu v hv
        rcases hrIdx_ne ⟨0, hk_pos⟩ with ⟨y₀, hy₀⟩
        rcases hrIdx_ne ⟨j.1, by omega⟩ with ⟨yj, hyj⟩
        have huy₀ : u < y₀ := hu y₀ hy₀
        rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
        · have hidx : (⟨0, hk_pos⟩ : Fin k) = ⟨j.1, by omega⟩ := Fin.ext hj0.symm
          rw [hidx] at hy₀
          exact lt_trans huy₀ (hv.1 y₀ hy₀)
        · have hy₀j : y₀ < yj :=
            hStrict _ _ (hrIdx_mono (Fin.lt_def.mpr hjpos)) y₀ hy₀ yj hyj
          exact lt_trans huy₀ (lt_trans hy₀j (hv.1 yj hyj))
      have hMR : ∀ A ∈ (List.finRange (k - 1)).map midS,
          ∀ B ∈ ([rightS] : List (Set ℝ)), ∀ u ∈ A, ∀ v ∈ B, u < v := by
        simp only [List.mem_singleton, List.mem_map, List.mem_finRange, true_and]
        rintro _ ⟨j, rfl⟩ _ rfl u hu v hv
        rcases hrIdx_ne ⟨j.1 + 1, by omega⟩ with ⟨z, hz⟩
        rcases hrIdx_ne ⟨k - 1, by omega⟩ with ⟨yk, hyk⟩
        have huz : u < z := hu.2 z hz
        rcases eq_or_lt_of_le (show j.1 + 1 ≤ k - 1 by omega) with heq | hlt_jk
        · have hidx : (⟨j.1 + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext heq
          rw [hidx] at hz
          exact lt_trans huz (hv z hz)
        · have hzyk : z < yk :=
            hStrict _ _ (hrIdx_mono (Fin.lt_def.mpr hlt_jk)) z hz yk hyk
          exact lt_trans huz (lt_trans hzyk (hv yk hyk))
      have hLR : ∀ u ∈ leftS, ∀ v ∈ rightS, u < v := by
        intro u hu v hv
        rcases hrIdx_ne ⟨0, hk_pos⟩ with ⟨y₀, hy₀⟩
        rcases hrIdx_ne ⟨k - 1, by omega⟩ with ⟨yk, hyk⟩
        have huy₀ : u < y₀ := hu y₀ hy₀
        rcases eq_or_lt_of_le (show 0 ≤ k - 1 by omega) with heq | hlt_0k
        · have hidx : (⟨0, hk_pos⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext heq
          rw [hidx] at hy₀
          exact lt_trans huy₀ (hv y₀ hy₀)
        · have hy₀k : y₀ < yk :=
            hStrict _ _ (hrIdx_mono (Fin.lt_def.mpr hlt_0k)) y₀ hy₀ yk hyk
          exact lt_trans huy₀ (lt_trans hy₀k (hv yk hyk))
      dsimp only [rawList]
      rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨List.pairwise_singleton _ _, hmid_p, hLM⟩, List.pairwise_singleton _ _, ?_⟩
      intro A hA B hB
      simp only [List.mem_singleton] at hB
      subst hB
      rw [List.mem_append] at hA
      rcases hA with hAL | hAM
      · simp only [List.mem_singleton] at hAL
        subst hAL
        exact hLR
      · exact hMR A hAM rightS (List.mem_singleton_self _)
    have hivs_pair : ivs.Pairwise (fun A B : Set ℝ ↦ ∀ u ∈ A, ∀ v ∈ B, u < v) :=
      hraw_pair.filter _
    let I : Fin ivs.length → Set ℝ := fun i ↦ ivs.get i
    have hI_ne : ∀ i : Fin ivs.length, (I i).Nonempty := fun i ↦
      of_decide_eq_true (List.mem_filter.mp (List.get_mem ivs i)).2
    have hI_ord : ∀ i : Fin ivs.length, (I i).OrdConnected := fun i ↦
      hraw_ord (I i) (List.mem_filter.mp (List.get_mem ivs i)).1
    have hI_strict : ∀ i j : Fin ivs.length, i < j → ∀ u ∈ I i, ∀ v ∈ I j, u < v :=
      fun i j hij ↦ List.pairwise_iff_get.mp hivs_pair i j hij
    have hI_disj : Pairwise (Disjoint on I) := by
      intro i j hij
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro u hui huj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact lt_irrefl u (hI_strict i j hlt u hui u huj)
      · exact lt_irrefl u (hI_strict j i hgt u huj u hui)
    refine ⟨ivs.length, hlen_le, I, hI_ne, hI_ord, hI_strict, hI_disj, ?_⟩
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    constructor
    · intro hx_not
      have hcut : ∀ q : Fin k,
          (∀ y ∈ H (rIdx q), x < y) ∨ (∀ y ∈ H (rIdx q), y < x) := by
        intro q
        by_contra! hboth
        rcases hboth with ⟨⟨y₁, hy₁, hy₁x⟩, ⟨y₂, hy₂, hxy₂⟩⟩
        exact hx_not (rIdx q) ((hOrd (rIdx q)).out hy₁ hy₂ ⟨hy₁x, hxy₂⟩)
      by_cases hL : ∀ y ∈ H (rIdx ⟨0, hk_pos⟩), x < y
      · have hmem_ivs : leftS ∈ ivs := by
          dsimp only [ivs, rawList]
          rw [List.mem_filter]
          exact ⟨by simp, decide_eq_true ⟨x, hL⟩⟩
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem_ivs
        exact ⟨i, by dsimp only [I]; rw [hi]; exact hL⟩
      · by_cases hR : ∀ y ∈ H (rIdx ⟨k - 1, by omega⟩), y < x
        · have hmem_ivs : rightS ∈ ivs := by
            dsimp only [ivs, rawList]
            rw [List.mem_filter]
            exact ⟨by simp, decide_eq_true ⟨x, hR⟩⟩
          obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem_ivs
          exact ⟨i, by dsimp only [I]; rw [hi]; exact hR⟩
        · have h0_gt : ∀ y ∈ H (rIdx ⟨0, hk_pos⟩), y < x :=
            (hcut ⟨0, hk_pos⟩).resolve_left hL
          have hk_lt : ∀ y ∈ H (rIdx ⟨k - 1, by omega⟩), x < y :=
            (hcut ⟨k - 1, by omega⟩).resolve_right hR
          let S_gt : Finset (Fin k) :=
            Finset.univ.filter fun q ↦ ∀ y ∈ H (rIdx q), y < x
          have hS_ne : S_gt.Nonempty :=
            ⟨⟨0, hk_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_gt⟩⟩
          let q₀ : Fin k := S_gt.max' hS_ne
          have hq₀_gt : ∀ y ∈ H (rIdx q₀), y < x :=
            (Finset.mem_filter.mp (Finset.max'_mem S_gt hS_ne)).2
          have hq₀_lt_last : q₀.1 < k - 1 := by
            by_contra! hge
            have heq : q₀ = ⟨k - 1, by omega⟩ := Fin.ext (by
              have hq2 : q₀.1 < k := q₀.2
              dsimp only
              omega)
            rw [heq] at hq₀_gt
            exact hR hq₀_gt
          have hq₁_lt : ∀ z ∈ H (rIdx ⟨q₀.1 + 1, by omega⟩), x < z := by
            refine (hcut ⟨q₀.1 + 1, by omega⟩).resolve_right fun hgt_next ↦ ?_
            have hmem_next : (⟨q₀.1 + 1, by omega⟩ : Fin k) ∈ S_gt :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt_next⟩
            have hle_max := Finset.le_max' S_gt _ hmem_next
            rw [Fin.le_def] at hle_max
            dsimp only at hle_max
            have hq₀_eq : (S_gt.max' hS_ne).1 = q₀.1 := rfl
            omega
          have hmem_mid : x ∈ midS ⟨q₀.1, hq₀_lt_last⟩ := ⟨hq₀_gt, hq₁_lt⟩
          have hmem_raw : midS ⟨q₀.1, hq₀_lt_last⟩ ∈ rawList := by
            dsimp only [rawList]
            exact List.mem_append_left _ (List.mem_append_right _
              (List.mem_map.mpr ⟨⟨q₀.1, hq₀_lt_last⟩, List.mem_finRange _, rfl⟩))
          have hmem_ivs : midS ⟨q₀.1, hq₀_lt_last⟩ ∈ ivs :=
            List.mem_filter.mpr ⟨hmem_raw, decide_eq_true ⟨x, hmem_mid⟩⟩
          obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem_ivs
          exact ⟨i, by dsimp only [I]; rw [hi]; exact hmem_mid⟩
    · rintro ⟨i, hxi⟩ r hxr
      obtain ⟨q, rfl⟩ := List.mem_iff_get.mp ((hR_mem r).mpr ⟨x, hxr⟩)
      have hmem_raw : I i ∈ rawList := (List.mem_filter.mp (List.get_mem ivs i)).1
      simp only [rawList, List.mem_append, List.mem_singleton, List.mem_map,
        List.mem_finRange, true_and] at hmem_raw
      rcases hmem_raw with (hL | ⟨j, hM⟩) | hR
      · rw [hL] at hxi
        rcases Nat.eq_zero_or_pos q.1 with hq0 | hqpos
        · have hidx : q = ⟨0, hk_pos⟩ := Fin.ext hq0
          rw [hidx] at hxr
          exact lt_irrefl x (hxi x hxr)
        · rcases hrIdx_ne ⟨0, hk_pos⟩ with ⟨y₀, hy₀⟩
          have hy₀x : y₀ < x :=
            hStrict _ _ (hrIdx_mono (Fin.lt_def.mpr hqpos)) y₀ hy₀ x hxr
          exact lt_irrefl x (lt_trans (hxi y₀ hy₀) hy₀x)
      · rw [← hM] at hxi
        by_cases hqj : q.1 ≤ j.1
        · rcases eq_or_lt_of_le hqj with heq | hlt_qj
          · have hidx : q = ⟨j.1, by omega⟩ := Fin.ext heq
            rw [hidx] at hxr
            exact lt_irrefl x (hxi.1 x hxr)
          · rcases hrIdx_ne ⟨j.1, by omega⟩ with ⟨yj, hyj⟩
            have hxyj : x < yj :=
              hStrict _ _ (hrIdx_mono (Fin.lt_def.mpr hlt_qj)) x hxr yj hyj
            exact lt_irrefl x (lt_trans hxyj (hxi.1 yj hyj))
        · have hj1 : j.1 + 1 ≤ q.1 := by omega
          rcases eq_or_lt_of_le hj1 with heq | hlt_jq
          · have hidx : (⟨j.1 + 1, by omega⟩ : Fin k) = q := Fin.ext heq
            rw [← hidx] at hxr
            exact lt_irrefl x (hxi.2 x hxr)
          · rcases hrIdx_ne ⟨j.1 + 1, by omega⟩ with ⟨zj, hzj⟩
            have hzjx : zj < x :=
              hStrict _ _ (hrIdx_mono (Fin.lt_def.mpr hlt_jq)) zj hzj x hxr
            exact lt_irrefl x (lt_trans (hxi.2 zj hzj) hzjx)
      · rw [hR] at hxi
        rcases eq_or_lt_of_le (show q.1 ≤ k - 1 by have := q.2; omega) with heq | hlt_qk
        · have hidx : q = ⟨k - 1, by omega⟩ := Fin.ext heq
          rw [hidx] at hxr
          exact lt_irrefl x (hxi x hxr)
        · rcases hrIdx_ne ⟨k - 1, by omega⟩ with ⟨yk, hyk⟩
          have hxyk : x < yk :=
            hStrict _ _ (hrIdx_mono (Fin.lt_def.mpr hlt_qk)) x hxr yk hyk
          exact lt_irrefl x (lt_trans hxyk (hxi yk hyk))

/-- **Spectral Theorem for `sNμD` verifying `UPP`** (`d ≥ 1`):
under `HasWeightedUSPP μ A`, `Σ_sNμD^UPP(A)` is a union of `m ≤ d` pairwise disjoint, strictly
ordered nonempty intervals (`Set.OrdConnected`), satisfying items `(i)`–`(iii)` of Theorem 3.15. -/
theorem spectral_theorem_uppSNmuD {d : ℕ} [NeZero d] {μ : DiscreteGrowthRate}
    {A : ℤ → Matrix (Fin d) (Fin d) ℝ} (hUSPP : HasWeightedUSPP μ A) :
    (∃ (m : ℕ) (_ : m ≤ d) (I : Fin m → Set ℝ),
      (∀ i : Fin m, (I i).Nonempty) ∧
      (∀ i : Fin m, (I i).OrdConnected) ∧
      (∀ i j : Fin m, i < j → ∀ u ∈ I i, ∀ v ∈ I j, u < v) ∧
      Pairwise (Disjoint on I) ∧
      uppSNmuSpectrum μ A = ⋃ i : Fin m, I i ∧
      (∀ ε : ℝ, HasNMuBoundedGrowth μ ε A →
        0 < m ∧ (uppSNmuSpectrum μ A).Nonempty ∧ Bornology.IsBounded (uppSNmuSpectrum μ A))) ∧
    (∀ γ ∈ uppSNmuResolvent μ A,
      ∃! P : ℤ → Matrix (Fin d) (Fin d) ℝ, AdmitsSNMuDProj μ (weightedSystem μ γ A) P) ∧
    (∀ γ ∈ uppSNmuResolvent μ A, ∀ ζ ∈ uppSNmuResolvent μ A,
      ∀ P Q : ℤ → Matrix (Fin d) (Fin d) ℝ,
        AdmitsSNMuDProj μ (weightedSystem μ γ A) P →
        AdmitsSNMuDProj μ (weightedSystem μ ζ A) Q →
        (P = Q ↔ connectedComponentIn (uppSNmuResolvent μ A) γ =
          connectedComponentIn (uppSNmuResolvent μ A) ζ)) := by
  have hItem2 : ∀ γ ∈ uppSNmuResolvent μ A,
      ∃! P : ℤ → Matrix (Fin d) (Fin d) ℝ, AdmitsSNMuDProj μ (weightedSystem μ γ A) P :=
    fun _ hγ ↦ existsUnique_proj_of_mem_uppSNmuResolvent hγ
  have hItem3 : ∀ γ ∈ uppSNmuResolvent μ A, ∀ ζ ∈ uppSNmuResolvent μ A,
      ∀ P Q : ℤ → Matrix (Fin d) (Fin d) ℝ,
        AdmitsSNMuDProj μ (weightedSystem μ γ A) P →
        AdmitsSNMuDProj μ (weightedSystem μ ζ A) Q →
        (P = Q ↔ connectedComponentIn (uppSNmuResolvent μ A) γ =
          connectedComponentIn (uppSNmuResolvent μ A) ζ) := by
    intro γ hγ ζ hζ P Q hP hQ
    constructor
    · rintro rfl
      exact connectedComponentIn_uppSNmuResolvent_eq_of_proj_eq hUSPP hγ hζ hP hQ
    · intro hgap
      have hd := uppDimMap_eq_of_connectedComponentIn_eq ⟨γ, hγ⟩ ⟨ζ, hζ⟩ hgap
      exact eq_proj_of_uppDimMap_eq hUSPP ⟨γ, hγ⟩ ⟨ζ, hζ⟩ hd hP hQ
  let H : Fin (d + 1) → Set ℝ := fun r ↦
    {γ : ℝ | ∃ hγ : γ ∈ uppSNmuResolvent μ A, uppDimMap μ A ⟨γ, hγ⟩ = r.1}
  have hH_union : (⋃ r : Fin (d + 1), H r) = uppSNmuResolvent μ A := by
    ext γ
    simp only [Set.mem_iUnion, H]
    constructor
    · rintro ⟨_, hγ, _⟩
      exact hγ
    · intro hγ
      exact ⟨⟨uppDimMap μ A ⟨γ, hγ⟩, Nat.lt_succ_of_le (uppDimMap_le μ A ⟨γ, hγ⟩)⟩, hγ, rfl⟩
  have hH_ord : ∀ r : Fin (d + 1), (H r).OrdConnected := by
    intro r
    rw [Set.ordConnected_iff]
    rintro γ ⟨hγ, hrγ⟩ ζ ⟨hζ, hrζ⟩ hle η ⟨hγη, hηζ⟩
    have hPγ := (existsUnique_proj_of_mem_uppSNmuResolvent hγ).choose_spec.1
    have hPζ := (existsUnique_proj_of_mem_uppSNmuResolvent hζ).choose_spec.1
    have hPQ := eq_proj_of_uppDimMap_eq hUSPP ⟨γ, hγ⟩ ⟨ζ, hζ⟩ (hrγ.trans hrζ.symm) hPγ hPζ
    rw [← hPQ] at hPζ
    have hgap := connectedComponentIn_uppSNmuResolvent_eq_of_proj_eq hUSPP hγ hζ hPγ hPζ
    have hsub := (connectedComponentIn_eq_iff_Icc_subset hγ hζ).mp hgap
    rw [min_eq_left hle, max_eq_right hle] at hsub
    have hη : η ∈ uppSNmuResolvent μ A := hsub ⟨hγη, hηζ⟩
    have hPη : AdmitsSNMuDProj μ (weightedSystem μ η A) _ :=
      (admitsProj_weightedSystem_of_Icc hγη hηζ).1 hPγ hPζ
    refine ⟨hη, ?_⟩
    rw [uppDimMap_eq_rank ⟨η, hη⟩ hPη 0, ← uppDimMap_eq_rank ⟨γ, hγ⟩ hPγ 0, hrγ]
  have hH_strict : ∀ r₁ r₂ : Fin (d + 1), r₁ < r₂ → ∀ x ∈ H r₁, ∀ y ∈ H r₂, x < y := by
    rintro r₁ r₂ hrlt x ⟨hx, hrx⟩ y ⟨hy, hry⟩
    by_contra! hyx
    rcases eq_or_lt_of_le hyx with heq_yx | hlt_yx
    · subst heq_yx
      have heq_sub : (⟨y, hx⟩ : uppSNmuResolvent μ A) = ⟨y, hy⟩ := rfl
      rw [heq_sub, hry] at hrx
      exact (Fin.ne_of_lt hrlt) (Fin.ext hrx.symm)
    · let Px := (existsUnique_proj_of_mem_uppSNmuResolvent hx).choose
      let Py := (existsUnique_proj_of_mem_uppSNmuResolvent hy).choose
      have hPx : AdmitsSNMuDProj μ (weightedSystem μ x A) Px :=
        (existsUnique_proj_of_mem_uppSNmuResolvent hx).choose_spec.1
      have hPy : AdmitsSNMuDProj μ (weightedSystem μ y A) Py :=
        (existsUnique_proj_of_mem_uppSNmuResolvent hy).choose_spec.1
      obtain ⟨hIm_x, _⟩ := hUSPP.im_and_ker hx hPx
      obtain ⟨hIm_y, _⟩ := hUSPP.im_and_ker hy hPy
      have hrng_le : LinearMap.range (Matrix.toEuclideanLin (Py 0)) ≤
          LinearMap.range (Matrix.toEuclideanLin (Px 0)) := by
        intro v hv
        rw [← mem_projectorImageManifold_iff, hIm_y] at hv
        have hv' := stableManifold_weightedSystem_mono hlt_yx.le hv
        rwa [← hIm_x, mem_projectorImageManifold_iff] at hv'
      have hfin_le := Submodule.finrank_mono hrng_le
      rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
        ← Matrix.rank_eq_finrank_range_toEuclideanLin,
        ← uppDimMap_eq_rank ⟨y, hy⟩ hPy 0, ← uppDimMap_eq_rank ⟨x, hx⟩ hPx 0,
        hry, hrx] at hfin_le
      exact not_lt_of_ge hfin_le (Fin.lt_def.mp hrlt)
  have hH_low : IsLowerSet (H 0) := by
    rintro x y hyx ⟨hx, hrx⟩
    have hPx := (existsUnique_proj_of_mem_uppSNmuResolvent hx).choose_spec.1
    have hPx_eq : (existsUnique_proj_of_mem_uppSNmuResolvent hx).choose = (fun _ ↦ 0) := by
      ext n : 1
      have hrn : ((existsUnique_proj_of_mem_uppSNmuResolvent hx).choose n).rank = 0 := by
        rw [← uppDimMap_eq_rank ⟨x, hx⟩ hPx n, hrx]
        rfl
      exact (eq_zero_or_eq_one_of_idem_rank (hPx.isInvariantProjector.idem n)).1 hrn
    rw [hPx_eq] at hPx
    obtain ⟨hIm_x, _⟩ := hUSPP.im_and_ker hx hPx
    rw [admitsSNMuDProj_iff] at hPx
    rcases hPx with ⟨α, β, θ, ν, hDx⟩
    rw [admitsSNMuDWith_iff] at hDx
    rcases hDx with ⟨hα, hβ, hθ, hν, K, hBx⟩
    rw [hasDichotomyBounds_iff] at hBx
    rcases hBx with ⟨hP0_x, hK, _, hbwd⟩
    have hP0_A : IsInvariantProjector A (fun _ ↦ 0) :=
      isInvariantProjector_weightedSystem_iff.mp hP0_x
    have hPy : AdmitsSNMuDProj μ (weightedSystem μ y A) (fun _ ↦ 0) := by
      refine admitsSNMuDProj_iff.mpr ⟨α, β, θ, ν, admitsSNMuDWith_iff.mpr
        ⟨hα, hβ, hθ, hν, K, hasDichotomyBounds_iff.mpr
          ⟨isInvariantProjector_weightedSystem_iff.mpr hP0_A, hK, fun k n _ ↦ ?_,
            fun k n hkn ↦ ?_⟩⟩⟩
      · simp only [mul_zero, norm_zero]
        exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (μ.div_nonneg k n) _))
          (Real.rpow_nonneg (μ.nonneg n) _)
      · rw [bwdComplEvol_weightedSystem_shift μ x y hP0_A hkn, norm_smul, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos (μ.div_pos k n) _)]
        have hrpow : (μ k / μ n) ^ (x - y) ≤ 1 := by
          have hexp_ge : (0 : ℝ) ≤ x - y := sub_nonneg.mpr hyx
          simpa only [Real.rpow_zero] using
            Real.rpow_le_rpow_of_exponent_ge (μ.div_pos k n) (μ.div_le_one_of_ge hkn) hexp_ge
        calc (μ k / μ n) ^ (x - y) * ‖bwdComplEvol (weightedSystem μ x A) (fun _ ↦ 0) k n‖
            ≤ 1 * (K * (μ k / μ n) ^ β * (μ n) ^ (intSign n * ν)) :=
              mul_le_mul hrpow (hbwd k n hkn) (norm_nonneg _) zero_le_one
          _ = K * (μ k / μ n) ^ β * (μ n) ^ (intSign n * ν) := one_mul _
    have hUSP_y : HasUSP (weightedSystem μ y A) := by
      rw [hasUSP_iff]
      intro z hz hbdd
      funext n
      rw [Pi.zero_apply]
      rw [Metric.isBounded_range_iff] at hbdd
      obtain ⟨B, hB⟩ := hbdd
      have hmem_S : (n, z n) ∈ stableManifold (weightedSystem μ y A) := by
        rw [mem_stableManifold_iff_fwdEvol_bdd]
        refine ⟨B + ‖z 0‖, fun k hk ↦ ?_⟩
        rw [← hz.eq_fwdEvol (le_trans (le_max_right 0 n) hk)]
        have hd := hB k 0
        rw [dist_eq_norm] at hd
        linarith [norm_sub_norm_le (z k) (z 0)]
      have hmem_Im : (n, z n) ∈
          projectorImageManifold (fun _ : ℤ ↦ (0 : Matrix (Fin d) (Fin d) ℝ)) := by
        rw [hIm_x]
        exact stableManifold_weightedSystem_mono hyx hmem_S
      rw [mem_projectorImageManifold_iff, map_zero, LinearMap.range_zero] at hmem_Im
      exact hmem_Im
    have hy : y ∈ uppSNmuResolvent μ A :=
      mem_uppSNmuResolvent_iff.mpr ⟨admitsSNMuD_iff.mpr ⟨fun _ ↦ 0, hPy⟩,
        (upp_and_splitting_of_sNmuD_of_usp hPy hUSP_y).2.2.2.2⟩
    exact ⟨hy, by rw [uppDimMap_eq_rank ⟨y, hy⟩ hPy 0]; simp⟩
  have hH_up : IsUpperSet (H (Fin.last d)) := by
    rintro x y hxy ⟨hx, hrx⟩
    have hPx := (existsUnique_proj_of_mem_uppSNmuResolvent hx).choose_spec.1
    have hPx_eq : (existsUnique_proj_of_mem_uppSNmuResolvent hx).choose = (fun _ ↦ 1) := by
      ext n : 1
      have hrn : ((existsUnique_proj_of_mem_uppSNmuResolvent hx).choose n).rank = d := by
        rw [← uppDimMap_eq_rank ⟨x, hx⟩ hPx n, hrx]
        rfl
      exact (eq_zero_or_eq_one_of_idem_rank (hPx.isInvariantProjector.idem n)).2 hrn
    rw [hPx_eq] at hPx
    obtain ⟨_, hKer_x⟩ := hUSPP.im_and_ker hx hPx
    rw [admitsSNMuDProj_iff] at hPx
    rcases hPx with ⟨α, β, θ, ν, hDx⟩
    rw [admitsSNMuDWith_iff] at hDx
    rcases hDx with ⟨hα, hβ, hθ, hν, K, hBx⟩
    rw [hasDichotomyBounds_iff] at hBx
    rcases hBx with ⟨_, hK, hfwd, _⟩
    have hPy : AdmitsSNMuDProj μ (weightedSystem μ y A) (fun _ ↦ 1) := by
      refine admitsSNMuDProj_iff.mpr ⟨α, β, θ, ν, admitsSNMuDWith_iff.mpr
        ⟨hα, hβ, hθ, hν, K, hasDichotomyBounds_one_of_fwd hK (fun k n hnk ↦ ?_) β ν⟩⟩
      rw [fwdEvol_weightedSystem_shift μ x y A hnk, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos (μ.div_pos k n) _)]
      have hrpow : (μ k / μ n) ^ (x - y) ≤ 1 := by
        have hexp_le : x - y ≤ (0 : ℝ) := sub_nonpos.mpr hxy
        simpa only [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_le (μ.one_le_div_of_le hnk) hexp_le
      have hf1 := hfwd k n hnk
      rw [mul_one] at hf1
      calc (μ k / μ n) ^ (x - y) * ‖fwdEvol (weightedSystem μ x A) k n‖
          ≤ 1 * (K * (μ k / μ n) ^ α * (μ n) ^ (intSign n * θ)) :=
            mul_le_mul hrpow hf1 (norm_nonneg _) zero_le_one
        _ = K * (μ k / μ n) ^ α * (μ n) ^ (intSign n * θ) := one_mul _
    have hUSP_y : HasUSP (weightedSystem μ y A) := by
      rw [hasUSP_iff]
      intro z hz hbdd
      funext n
      rw [Pi.zero_apply]
      rw [Metric.isBounded_range_iff] at hbdd
      obtain ⟨B, hB⟩ := hbdd
      have hmem_U : (n, z n) ∈ unstableManifold (weightedSystem μ y A) := by
        rw [mem_unstableManifold_iff]
        exact ⟨z, hz, rfl, Metric.isBounded_range_iff.mpr ⟨B, fun i j ↦ hB i.1 j.1⟩⟩
      have hmem_Ker : (n, z n) ∈
          projectorKerManifold (fun _ : ℤ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) := by
        rw [hKer_x]
        exact unstableManifold_weightedSystem_anti hxy hmem_U
      rw [mem_projectorKerManifold_iff, LinearMap.mem_ker,
        toEuclideanLin_one_apply_uspp] at hmem_Ker
      exact hmem_Ker
    have hy : y ∈ uppSNmuResolvent μ A :=
      mem_uppSNmuResolvent_iff.mpr ⟨admitsSNMuD_iff.mpr ⟨fun _ ↦ 1, hPy⟩,
        (upp_and_splitting_of_sNmuD_of_usp hPy hUSP_y).2.2.2.2⟩
    exact ⟨hy, by rw [uppDimMap_eq_rank ⟨y, hy⟩ hPy 0]; simp⟩
  obtain ⟨m, hm_le, I, hI_ne, hI_ord, hI_strict, hI_disj, heq_union⟩ :=
    compl_union_ordConnected_eq_intervals H hH_ord hH_strict hH_low hH_up
  have hcompl : (uppSNmuResolvent μ A)ᶜ = uppSNmuSpectrum μ A := by
    ext x
    rw [Set.mem_compl_iff, mem_uppSNmuResolvent_iff, mem_uppSNmuSpectrum_iff]
  rw [hH_union, hcompl] at heq_union
  refine ⟨⟨m, hm_le, I, hI_ne, hI_ord, hI_strict, hI_disj, heq_union, fun ε hBG ↦ ?_⟩,
    hItem2, hItem3⟩
  have hbdd := (isBounded_nmuSpectrum_of_hasNMuBoundedGrowth hBG).2.1
  rcases hasNMuBoundedGrowth_iff.mp hBG with ⟨hε_pos, K, a, hG⟩
  let γ_lo : ℝ := -(a + ε) - 1
  let γ_hi : ℝ := (a + ε) + 1
  have hP0_lo : AdmitsNMuDProj μ (weightedSystem μ γ_lo A) (fun _ ↦ 0) :=
    admitsNMuDProj_iff.mpr ⟨-1, -γ_lo - a, 0, ε,
      admitsNMuDWith_zero_of_boundedGrowth hG (by dsimp only [γ_lo]; linarith)⟩
  have hP1_hi : AdmitsNMuDProj μ (weightedSystem μ γ_hi A) (fun _ ↦ 1) :=
    admitsNMuDProj_iff.mpr ⟨a - γ_hi, 1, ε, 0,
      admitsNMuDWith_one_of_boundedGrowth hG (by dsimp only [γ_hi]; linarith)⟩
  have hlo_res : γ_lo ∈ uppSNmuResolvent μ A :=
    (resolvent_inclusions μ A).2.1
      (mem_nmuResolvent_iff.mpr (admitsNMuD_iff.mpr ⟨fun _ ↦ 0, hP0_lo⟩))
  have hhi_res : γ_hi ∈ uppSNmuResolvent μ A :=
    (resolvent_inclusions μ A).2.1
      (mem_nmuResolvent_iff.mpr (admitsNMuD_iff.mpr ⟨fun _ ↦ 1, hP1_hi⟩))
  have hne_spec : (uppSNmuSpectrum μ A).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have huniv : uppSNmuResolvent μ A = Set.univ := by
      rw [← compl_compl (uppSNmuResolvent μ A), hcompl, h_empty, Set.compl_empty]
    have hsub : Set.Icc (min γ_lo γ_hi) (max γ_lo γ_hi) ⊆ uppSNmuResolvent μ A := by
      rw [huniv]
      exact Set.subset_univ _
    have hgap := (connectedComponentIn_eq_iff_Icc_subset hlo_res hhi_res).mpr hsub
    have h01 := (hItem3 γ_lo hlo_res γ_hi hhi_res (fun _ ↦ 0) (fun _ ↦ 1)
      hP0_lo.to_admitsSNMuDProj hP1_hi.to_admitsSNMuDProj).mpr hgap
    have hrk := congrArg Matrix.rank (congrFun h01 0)
    simp only [Matrix.rank_zero, Matrix.rank_one, Fintype.card_fin] at hrk
    exact (NeZero.ne d) hrk.symm
  have hm_pos : 0 < m := by
    by_contra! hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_le_zero hm0
    subst hm_zero
    rw [Set.iUnion_of_empty] at heq_union
    rw [heq_union] at hne_spec
    exact Set.not_nonempty_empty hne_spec
  exact ⟨hm_pos, hne_spec, hbdd⟩

end Papers.arxiv_2501_04676
