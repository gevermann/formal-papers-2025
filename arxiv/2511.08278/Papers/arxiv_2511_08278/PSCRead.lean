module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Zhao, Haobo Jia, Zhuqing Jia, "Robust
   Dynamic Coded Distributed Storage with Partially Storage Constrained Servers",
   arXiv:2511.08278 (v1), https://arxiv.org/abs/2511.08278v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_08278/README.md.
-/

public import Papers.arxiv_2511_08278.Converse
public import Papers.arxiv_2511_08278.LPBounds
public import Papers.arxiv_2511_08278.AlgebraicUpdate
public import Papers.arxiv_2511_08278.EntropyTools
public import Mathlib.Probability.ProductMeasure

/-!
# Partially Storage-Constrained Cauchy-Staircase Storage and Read Scheme

Operational probability-space construction of the heterogeneous Cauchy-staircase storage states
and read operations (`PSCParams`, $S < K_c$), proving $R_r$-recoverability, the $(K_c, S)$
storage constraint, $\Omega$-security, and exact achievability of the download linear-programming
bound `minDownloadLP` (`arXiv:2511.08278v1`, `rdcds.tex`).

## Main declarations

- **Entropy, noise bijectivity, and infinite-product helpers**:
  `card_pi_fin_fun`, `qaryEntropyRV_le_nat_of_card_eq_pow`, `mutualInfoRV_comp_right_eq_zero`,
  `measurable_of_finite_singleton`, `scGen_noise_bijective_of_card_omega`, `iicSuccEquiv`,
  `iicZeroEquiv`, `infinitePi_uniform_props`, `avail_split_cards`.
- **Heterogeneous storage carrier and state**: `PSCPrimaryVec`, `PSCSecondaryVec`, `PSCStorage`,
  `PSCNoise₁Raw`, `PSCNoise₂Raw`, `PSCStateSpace`, `toFullNoise₁`, `toFullNoise₂`, `ofFullNoise₁`,
  `ofFullNoise₂`, `card_PSCStorage_of_lt`, `card_PSCSecondaryVec`, `card_PSCStorage_of_ge`,
  `pscEncodeStor`, `pscStorageState`, `pscStorageState_unconstrained_storageBound`,
  `pscStorageState_omega_secure`.
- **Heterogeneous read operation and trajectory request interface**: `PSCReadCase2Dl`,
  `pscReadStep_exists`, `OpSpec`, `OpSpec.matchesOptimal`.

## Source correspondence

In `rdcds.tex` (`arXiv:2511.08278v1`):
- Section V-B (`Construction of the Storage`): `PSCStorage`, `pscEncodeStor`, `pscStorageState`,
  and `pscStorageState_omega_secure`.
- Section V-B (`Execution of the Read Operation`, Cases 1 and 2): `PSCReadCase2Dl` and
  `pscReadStep_exists`.

## Formalization Notes

None in this operational wrapper; all Section V-B algebraic errata are resolved in
`Papers/arxiv_2511_08278/AlgebraicUpdate.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2511_08278

universe u v s w

/-! ### 1. Entropy, Noise Bijectivity, and Infinite-Product Helpers -/

section Helpers

/-- Cardinality of a dependent product of finite-length vectors over `F`. -/
lemma card_pi_fin_fun {K : ℕ} (c : Fin K → ℕ) (F : Type*) [Fintype F] :
    Fintype.card (∀ j : Fin K, Fin (c j) → F) = (Fintype.card F) ^ (∑ j : Fin K, c j) := by
  rw [Fintype.card_pi]; simp [Finset.prod_pow_eq_pow_sum]

/-- Base-$q$ Shannon entropy of a random variable into a finite type of cardinality `|F|^k` is at
most `k`. -/
lemma qaryEntropyRV_le_nat_of_card_eq_pow {Ω X F : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype F] [Field F] (U : Ω → X) (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℕ} (hcard : Fintype.card X = (Fintype.card F) ^ k) :
    qaryEntropyRV F U P ≤ k := by
  have hle := qaryEntropyRV_le_log_card F U P
  rw [hcard, Nat.cast_pow, Real.log_pow] at hle
  have hlog : 0 < Real.log (Fintype.card F) :=
    Real.log_pos (by exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F))
  rwa [mul_div_cancel_right₀ _ hlog.ne'] at hle

/-- Data-processing inequality for zero mutual information under deterministic post-composition. -/
lemma mutualInfoRV_comp_right_eq_zero {Ω U_ty V_ty W_ty : Type*} [MeasurableSpace Ω]
    [Finite U_ty] [MeasurableSpace U_ty] [MeasurableSingletonClass U_ty]
    [Finite V_ty] [MeasurableSpace V_ty] [MeasurableSingletonClass V_ty]
    [Finite W_ty] [MeasurableSpace W_ty] [MeasurableSingletonClass W_ty]
    {U : Ω → U_ty} {V : Ω → V_ty} {g : V_ty → W_ty} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hg : Measurable g)
    (hI : mutualInfoRV U V P = 0) :
    mutualInfoRV U (fun ω ↦ g (V ω)) P = 0 := by
  let _ : Fintype V_ty := Fintype.ofFinite V_ty
  let _ : Fintype W_ty := Fintype.ofFinite W_ty
  have hW : AEMeasurable (fun ω ↦ g (V ω)) P := hg.comp_aemeasurable hV
  rw [mutualInfoRV_comm hU hW]
  rw [mutualInfoRV_comm hU hV] at hI
  exact mutualInfoRV_eq_zero_of_condEntropy_eq_zero hW hV hU hI
    (condEntropyRVReal_comp_self hg hV)

/-- Any function out of a finite measurable space with measurable singletons is measurable. -/
lemma measurable_of_finite_singleton {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  @Measurable.of_discrete α β _ _ MeasurableSingletonClass.toDiscreteMeasurableSpace f

private lemma bijective_triangular_gen {α β γ δ : Type*} {f : α → γ} {g : α → β → δ}
    (hf : Function.Bijective f) (hg : ∀ a, Function.Bijective (g a)) :
    Function.Bijective (fun p : α × β ↦ (f p.1, g p.1 p.2)) := by
  refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ ?_, fun ⟨c, d⟩ ↦ ?_⟩
  · have ha : a₁ = a₂ := hf.1 (congrArg Prod.fst h); subst ha
    exact Prod.ext rfl ((hg a₁).1 (congrArg Prod.snd h))
  · obtain ⟨a, ha⟩ := hf.2 c; obtain ⟨b, hb⟩ := (hg a).2 d
    exact ⟨⟨a, b⟩, Prod.ext ha hb⟩

private lemma bijective_pi_gen {ι : Type*} {α β : ι → Type*} {f : ∀ i, α i → β i}
    (hf : ∀ i, Function.Bijective (f i)) :
    Function.Bijective (fun x : ∀ i, α i ↦ fun i ↦ f i (x i)) := by
  refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ?_⟩
  · ext i; exact (hf i).1 (congrFun h i)
  · refine ⟨fun i ↦ Function.surjInv (hf i).2 (y i), ?_⟩
    ext i; exact Function.surjInv_eq (hf i).2 (y i)

private lemma scGen_zero_of_prefix_zero (sp : StaircaseSpec) {F : Type*} [Zero F]
    (Z : ScFullNoise sp F) (k : ℕ) (hk : ∀ r : Fin sp.G, r.1 < k → Z r = 0)
    (r : ℕ) (hr_lt : r < k) (hr_G : r < sp.G) :
    scGen sp 0 Z ⟨r, hr_G⟩ = 0 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    cases r with
    | zero =>
      rw [scGen_def_zero, reshapeMat_zero, hk ⟨0, hr_G⟩ hr_lt]
      exact assembleBlock_zero sp ⟨0, sp.hG_pos⟩
    | succ m =>
      rw [scGen_def_succ]
      have hrep : (fun r' : Fin (m + 1) ↦ fun col ↦ scGen sp 0 Z
            ⟨r'.1, r'.isLt.trans hr_G⟩
            ⟨sp.R_thresh + m - r'.1, sp.hrep_bounds m hr_G r'⟩ col) = 0 := by
        ext r' col; rw [ih r'.1 r'.2 (lt_trans r'.2 hr_lt) (lt_trans r'.2 hr_G)]; rfl
      rw [hrep, concatVec_zero, reshapeMat_zero, hk ⟨m + 1, hr_G⟩ hr_lt]
      exact assembleBlock_zero sp ⟨m + 1, hr_G⟩

/-- For any `StaircaseSpec` with `sp.β j = sp.α j + Ω`, any message `W`, and any `Ω`-subset `𝒳`
of servers, the noise-to-observation map `Z ↦ C(𝒳, :) * scGen sp W Z` is bijective. -/
theorem scGen_noise_bijective_of_card_omega (sp : StaircaseSpec) (Ω : ℕ)
    (hβ_eq : ∀ j : Fin sp.G, sp.β j = sp.α j + Ω) {M_srv : ℕ} {F : Type*} [Field F]
    (C : Matrix (Fin M_srv) (Fin sp.R_rows) F)
    (hC : ∀ {m : ℕ} {r : Fin m → Fin M_srv} {c : Fin m → Fin sp.R_rows},
      Function.Injective r → Function.Injective c → IsUnit (C.submatrix r c))
    (𝒳 : Finset (Fin M_srv)) (h𝒳 : 𝒳.card = Ω) (W : Fin sp.L_msg → F) :
    Function.Bijective
      (fun Z : ScFullNoise sp F ↦ fun j : Fin sp.G ↦
        (C.submatrix (𝒳.orderEmbOfFin h𝒳) id) * scGen sp W Z j) := by
  classical
  let V := ScFullNoise sp F
  let Obs := ∀ j : Fin sp.G, Matrix (Fin Ω) (Fin (sp.γ j)) F
  let C_𝒳 := C.submatrix (𝒳.orderEmbOfFin h𝒳) id
  let Φ : (Fin sp.L_msg → F) → V → Obs := fun W' Z j ↦ C_𝒳 * scGen sp W' Z j
  have hshift : Φ W = fun Z ↦ Φ 0 Z + Φ W 0 := by
    ext Z j r col; dsimp [Φ]; conv_lhs => rw [← zero_add W, ← add_zero Z]
    rw [scGen_add, Matrix.mul_add]; rfl
  let linΦ : V →ₗ[F] Obs :=
    { toFun := Φ 0
      map_add' := fun Z₁ Z₂ ↦ by
        ext j r col; dsimp [Φ]; conv_lhs => rw [← zero_add (0 : Fin sp.L_msg → F)]
        rw [scGen_add, Matrix.mul_add]; rfl
      map_smul' := fun a Z ↦ by
        ext j r col; have h0 : (0 : Fin sp.L_msg → F) = a • 0 := (smul_zero a).symm
        have hgen : scGen sp 0 (a • Z) j = a • scGen sp 0 Z j := by
          conv_lhs => rw [h0, scGen_smul]
        dsimp [Φ]; rw [hgen, Matrix.mul_smul]; rfl }
  have hinj : Function.Injective linΦ := by
    rw [injective_iff_map_eq_zero]; intro Z hΦ
    suffices hkey : ∀ (jVal : ℕ) (hj : jVal < sp.G), Z ⟨jVal, hj⟩ = 0 by
      ext j r col; exact congrFun (congrFun (hkey j.1 j.2) r) col
    intro jVal
    induction jVal using Nat.strong_induction_on with
    | ind jVal ih =>
      intro hj; let jG : Fin sp.G := ⟨jVal, hj⟩
      have hprefix : ∀ r : Fin sp.G, r.1 < jVal → Z r = 0 := fun r hr ↦ ih r.1 hr r.2
      let M_j := scGen sp 0 Z jG
      have hM_j_eq : M_j = assembleBlock sp jG 0 (Z jG) := by
        cases jVal with
        | zero =>
          change scGen sp 0 Z ⟨0, _⟩ = _
          rw [scGen_def_zero, reshapeMat_zero]
        | succ k =>
          change scGen sp 0 Z ⟨k + 1, _⟩ = _
          rw [scGen_def_succ]
          have hrep : (fun r : Fin (k + 1) ↦ fun col ↦ scGen sp 0 Z
                ⟨r.1, r.isLt.trans hj⟩
                ⟨sp.R_thresh + k - r.1, sp.hrep_bounds k hj r⟩ col) = 0 := by
            ext r col
            rw [scGen_zero_of_prefix_zero sp Z (k + 1) hprefix r.1 r.2 (lt_trans r.2 hj)]; rfl
          simp only [hrep, concatVec_zero, reshapeMat_zero]; dsimp [jG]
      have hmul : C_𝒳 * M_j = 0 := congrFun hΦ jG
      let c : Fin Ω ↪ Fin sp.R_rows :=
        { toFun := fun i ↦ ⟨sp.α jG + i.1, by have := hβ_eq jG; have := sp.hβ_le jG; omega⟩
          inj' := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega) }
      have hzero : ∀ i : Fin Ω, (0 : Matrix (Fin sp.R_rows) (Fin (sp.γ jG)) F) (c i) = 0 :=
        fun _ ↦ rfl
      have heq : ∀ r : Fin sp.R_rows, r ∉ Set.range c → M_j r = 0 := fun r hr ↦ by
        ext col; rw [hM_j_eq]; simp only [assembleBlock_apply]
        by_cases hα : r.1 < sp.α jG
        · rw [dite_eq_left hα]; rfl
        · rw [dite_eq_right hα]; by_cases hβ : r.1 < sp.β jG
          · exfalso; have := hβ_eq jG
            exact hr ⟨⟨r.1 - sp.α jG, by omega⟩,
              Fin.ext (by change sp.α jG + (r.1 - sp.α jG) = r.1; omega)⟩
          · rw [dite_eq_right hβ]; rfl
      have hsplit := matrix_mul_split_rows C_𝒳 M_j 0 c.injective hzero heq
      rw [hmul, Matrix.mul_zero, add_zero, Matrix.submatrix_submatrix] at hsplit
      have hdet : IsUnit (C.submatrix (𝒳.orderEmbOfFin h𝒳) c).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (hC (𝒳.orderEmbOfFin h𝒳).injective c.injective)
      have hsub_zero : M_j.submatrix c id = 0 := by
        have h := congrArg ((C.submatrix (𝒳.orderEmbOfFin h𝒳) c)⁻¹ * ·) hsplit
        simpa [Matrix.nonsing_inv_mul_cancel_left _ _ hdet] using h.symm
      ext i col
      have hβ_jG := hβ_eq ⟨jVal, hj⟩; have hi_lt := i.2
      let idx : Fin Ω := ⟨i.1, by omega⟩
      have hi := congrFun (congrFun hsub_zero idx) col
      have hval : M_j (c idx) col = Z jG i col := by
        rw [hM_j_eq]; simp only [assembleBlock_apply]
        change (if h1 : sp.α ⟨jVal, hj⟩ + i.1 < sp.α ⟨jVal, hj⟩ then _
          else if h2 : sp.α ⟨jVal, hj⟩ + i.1 < sp.β ⟨jVal, hj⟩ then
            Z ⟨jVal, hj⟩ ⟨sp.α ⟨jVal, hj⟩ + i.1 - sp.α ⟨jVal, hj⟩, _⟩ col
          else 0) = _
        have hα : ¬ sp.α ⟨jVal, hj⟩ + i.1 < sp.α ⟨jVal, hj⟩ := by omega
        have hβ : sp.α ⟨jVal, hj⟩ + i.1 < sp.β ⟨jVal, hj⟩ := by omega
        rw [dite_eq_right hα, dite_eq_left hβ]
        have hfin : (⟨sp.α ⟨jVal, hj⟩ + i.1 - sp.α ⟨jVal, hj⟩, by omega⟩ :
            Fin (sp.β ⟨jVal, hj⟩ - sp.α ⟨jVal, hj⟩)) = i := by
          ext; dsimp; omega
        rw [hfin]
      change Z jG i col = 0; rwa [← hval]
  let e : V ≃ₗ[F] Obs :=
    { toFun := fun Z j ↦ (Z j).submatrix (finCongr (by have := hβ_eq j; omega)).symm id
      invFun := fun Y j ↦ (Y j).submatrix (finCongr (by have := hβ_eq j; omega)) id
      left_inv := fun Z ↦ by ext j r c; simp
      right_inv := fun Y ↦ by ext j r c; simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hbij0 : Function.Bijective (Φ 0) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.finrank_eq).mp hinj⟩
  change Function.Bijective (Φ W); rw [hshift]; exact (Equiv.addRight (Φ W 0)).bijective.comp hbij0

/-- Equivalence splitting `Finset.Iic (t + 1)` into prefix `Finset.Iic t` and coordinate `t + 1`.
-/
def iicSuccEquiv (X : ℕ → Type u) (t : ℕ) :
    (∀ i : Finset.Iic (t + 1), X i) ≃ (∀ i : Finset.Iic t, X i) × X (t + 1) where
  toFun f :=
    (fun i ↦ f ⟨i.1, Finset.mem_Iic.2 ((Finset.mem_Iic.1 i.2).trans (Nat.le_succ t))⟩,
     f ⟨t + 1, Finset.mem_Iic.2 le_rfl⟩)
  invFun p i :=
    if hi : i.1 ≤ t then p.1 ⟨i.1, Finset.mem_Iic.2 hi⟩
    else cast (congrArg X (show t + 1 = i.1 by have := Finset.mem_Iic.1 i.2; omega)) p.2
  left_inv f := by
    ext ⟨i, hi⟩; simp only [Finset.mem_Iic] at hi
    by_cases h : i ≤ t
    · simp [h]
    · have heq : i = t + 1 := by omega
      subst heq; simp
  right_inv p := by
    rcases p with ⟨f, x⟩; ext ⟨i, hi⟩
    · dsimp only; simp only [Finset.mem_Iic] at hi; rw [dite_eq_left hi]
    · dsimp only; rw [dite_eq_right (Nat.not_succ_le_self t)]; rfl

/-- Equivalence identifying `Finset.Iic 0` with coordinate `0`. -/
def iicZeroEquiv (X : ℕ → Type u) : (∀ i : Finset.Iic 0, X i) ≃ X 0 where
  toFun f := f ⟨0, Finset.mem_Iic.2 le_rfl⟩
  invFun x i := cast (congrArg X (show 0 = i.1 by have := Finset.mem_Iic.1 i.2; omega)) x
  left_inv f := by
    ext ⟨i, hi⟩; have heq : i = 0 := by have := Finset.mem_Iic.1 hi; omega
    subst heq; simp
  right_inv _ := rfl

/-- Prefix uniformity and step-by-step independence for infinite products of uniform measures. -/
lemma infinitePi_uniform_props (X : ℕ → Type u) [∀ t, Fintype (X t)]
    [∀ t, Nonempty (X t)] [∀ t, MeasurableSpace (X t)] [∀ t, MeasurableSingletonClass (X t)] :
    let P := Measure.infinitePiNat (fun t ↦ (PMF.uniformFintype (X t)).toMeasure)
    IsProbabilityMeasure P ∧
      P.map (fun ω ↦ ω 0) = (PMF.uniformFintype (X 0)).toMeasure ∧
      ∀ t : ℕ,
        P.map (Finset.Iic t).restrict = (PMF.uniformFintype (∀ i : Finset.Iic t, X i)).toMeasure ∧
        P.map (fun ω ↦ ω (t + 1)) = (PMF.uniformFintype (X (t + 1))).toMeasure ∧
        (Finset.Iic t).restrict ⟂ᵢ[P] (fun ω ↦ ω (t + 1)) := by
  intro P
  let _ : ∀ t, DiscreteMeasurableSpace (X t) :=
    fun _ ↦ MeasurableSingletonClass.toDiscreteMeasurableSpace
  have hprob : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have hres : ∀ s : Finset ℕ, P.map s.restrict = (PMF.uniformFintype (∀ i : s, X i)).toMeasure :=
    fun s ↦ by
      dsimp only [P]; rw [Measure.infinitePiNat_map_restrict _ s, uniformFintype_toMeasure_pi]
  have h0 : P.map (fun ω ↦ ω 0) = (PMF.uniformFintype (X 0)).toMeasure := by
    have hcomp : (fun ω : ∀ t, X t ↦ ω 0) = iicZeroEquiv X ∘ (Finset.Iic 0).restrict := rfl
    rw [hcomp]
    exact map_uniformFintype_comp_bij (Finset.measurable_restrict (Finset.Iic 0)).aemeasurable
      (hres (Finset.Iic 0)) (iicZeroEquiv X)
  refine ⟨hprob, h0, fun t ↦ ?_⟩
  have hcomp : (fun ω : ∀ t, X t ↦ ((Finset.Iic t).restrict ω, ω (t + 1))) =
      iicSuccEquiv X t ∘ (Finset.Iic (t + 1)).restrict := rfl
  have hprod : P.map (fun ω ↦ ((Finset.Iic t).restrict ω, ω (t + 1))) =
      (PMF.uniformFintype ((∀ i : Finset.Iic t, X i) × X (t + 1))).toMeasure := by
    rw [hcomp]
    exact map_uniformFintype_comp_bij (Finset.measurable_restrict (Finset.Iic (t + 1))).aemeasurable
      (hres (Finset.Iic (t + 1))) (iicSuccEquiv X t)
  exact indepFun_of_map_prod_eq_uniformFintype
    (Finset.measurable_restrict (Finset.Iic t)).aemeasurable
    (measurable_pi_apply (t + 1)).aemeasurable hprod

/-- Partition of available servers `Finset.univ \ D` into unconstrained (`S ≤ n`) and constrained
(`n < S`) subsets. -/
lemma avail_split_cards (p : RDCDSParams) (D : Finset (Fin p.N)) :
    let D₁ := D.filter (fun n : Fin p.N ↦ p.S ≤ n.1)
    let D₂ := D.filter (fun n : Fin p.N ↦ n.1 < p.S)
    let A := (Finset.univ \ D).filter (fun n : Fin p.N ↦ p.S ≤ n.1)
    let B := (Finset.univ \ D).filter (fun n : Fin p.N ↦ n.1 < p.S)
    Disjoint A B ∧ A ∪ B = Finset.univ \ D ∧
      A.card = p.N - p.S - D₁.card ∧ B.card = p.S - D₂.card ∧
      D₁.card ≤ p.N - p.S ∧ D₂.card ≤ p.S ∧ D₁.card + D₂.card = D.card := by
  intro D₁ D₂ A B
  have hdisj : Disjoint A B := Finset.disjoint_filter.2 fun _ _ h₁ h₂ ↦ not_lt.2 h₁ h₂
  have hunion : A ∪ B = Finset.univ \ D := by
    ext n; simp only [A, B, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun h ↦ (le_or_gt p.S n.1).elim (fun hle ↦ Or.inl ⟨h, hle⟩) (fun hlt ↦ Or.inr ⟨h, hlt⟩)⟩
  have hU_card : (Finset.univ.filter fun n : Fin p.N ↦ p.S ≤ n.1).card = p.N - p.S := by
    have hcard : (Finset.univ : Finset (Fin (p.N - p.S))).card =
        (Finset.univ.filter fun n : Fin p.N ↦ p.S ≤ n.1).card :=
      Finset.card_bij (fun (t : Fin (p.N - p.S)) _ ↦
          (⟨p.S + t.1, by have := p.hS_le; omega⟩ : Fin p.N))
        (fun t _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun r hr ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact ⟨⟨r.1 - p.S, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    simpa using hcard.symm
  have hC_card : (Finset.univ.filter fun n : Fin p.N ↦ n.1 < p.S).card = p.S := by
    have hcard : (Finset.univ : Finset (Fin p.S)).card =
        (Finset.univ.filter fun n : Fin p.N ↦ n.1 < p.S).card :=
      Finset.card_bij (fun (t : Fin p.S) _ ↦ (⟨t.1, t.2.trans_le p.hS_le⟩ : Fin p.N))
        (fun t _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact t.2)
        (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun r hr ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact ⟨⟨r.1, hr⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simpa using hcard.symm
  have hD₁_sub : D₁ ⊆ Finset.univ.filter (fun n : Fin p.N ↦ p.S ≤ n.1) :=
    fun r hr ↦ Finset.mem_filter.2 ⟨Finset.mem_univ r, (Finset.mem_filter.1 hr).2⟩
  have hD₂_sub : D₂ ⊆ Finset.univ.filter (fun n : Fin p.N ↦ n.1 < p.S) :=
    fun r hr ↦ Finset.mem_filter.2 ⟨Finset.mem_univ r, (Finset.mem_filter.1 hr).2⟩
  have hA_eq : A = (Finset.univ.filter fun n : Fin p.N ↦ p.S ≤ n.1) \ D₁ := by
    ext r; simp only [A, D₁, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hB_eq : B = (Finset.univ.filter fun n : Fin p.N ↦ n.1 < p.S) \ D₂ := by
    ext r; simp only [B, D₂, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hA_card : A.card = p.N - p.S - D₁.card := by
    rw [hA_eq, Finset.card_sdiff_of_subset hD₁_sub, hU_card]
  have hB_card : B.card = p.S - D₂.card := by
    rw [hB_eq, Finset.card_sdiff_of_subset hD₂_sub, hC_card]
  have hD₁_le : D₁.card ≤ p.N - p.S := (Finset.card_le_card hD₁_sub).trans_eq hU_card
  have hD₂_le : D₂.card ≤ p.S := (Finset.card_le_card hD₂_sub).trans_eq hC_card
  have hD_add : D₁.card + D₂.card = D.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h₁ h₂ ↦ not_lt.2 h₁ h₂)]
    congr 1; ext r; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun h ↦ (le_or_gt p.S r.1).elim (fun hle ↦ Or.inl ⟨h, hle⟩) (fun hlt ↦ Or.inr ⟨h, hlt⟩)⟩
  exact ⟨hdisj, hunion, hA_card, hB_card, hD₁_le, hD₂_le, hD_add⟩

end Helpers

/-! ### 2. Partially Storage-Constrained Storage State and Read Operation (`PSCParams`) -/

section PSCOperational

/-- Primary storage alphabet at a single server for `PSCParams`. -/
def PSCPrimaryVec (hp : PSCParams) (F : Type u) : Type u :=
  ∀ j : Fin hp.G₁, Fin (hp.γ j) → F

/-- `Fintype` instance on `PSCPrimaryVec`. -/
instance instFintypePSCPrimaryVec (hp : PSCParams) (F : Type u) [Fintype F] :
    Fintype (PSCPrimaryVec hp F) := Pi.instFintype

/-- `Nonempty` instance on `PSCPrimaryVec`. -/
instance instNonemptyPSCPrimaryVec (hp : PSCParams) (F : Type u) [Nonempty F] :
    Nonempty (PSCPrimaryVec hp F) := Pi.instNonempty

/-- Secondary re-encoded storage alphabet at an unconstrained server for `PSCParams`. -/
def PSCSecondaryVec (hp : PSCParams) (F : Type u) : Type u :=
  Fin hp.P → ∀ k : Fin hp.G₂, Fin (hp.γ' k) → F

/-- `Fintype` instance on `PSCSecondaryVec`. -/
instance instFintypePSCSecondaryVec (hp : PSCParams) (F : Type u) [Fintype F] :
    Fintype (PSCSecondaryVec hp F) := Pi.instFintype

/-- `Nonempty` instance on `PSCSecondaryVec`. -/
instance instNonemptyPSCSecondaryVec (hp : PSCParams) (F : Type u) [Nonempty F] :
    Nonempty (PSCSecondaryVec hp F) := Pi.instNonempty

/-- Server storage alphabet `PSCStorage hp F n`: stores `PSCPrimaryVec` at every server, and
additionally `PSCSecondaryVec` at unconstrained servers (`S ≤ n`). -/
@[ext]
structure PSCStorage (hp : PSCParams) (F : Type u) (n : Fin hp.toRDCDSParams.N) : Type u where
  /-- Primary staircase storage vector. -/
  stor₁ : PSCPrimaryVec hp F
  /-- Secondary re-encoded staircase storage vector (present when `S ≤ n`). -/
  stor₂ : ¬ n.1 < hp.toRDCDSParams.S → PSCSecondaryVec hp F

/-- `Fintype` instance on `PSCStorage`. -/
instance instFintypePSCStorage (hp : PSCParams) (F : Type u) [Fintype F]
    (n : Fin hp.toRDCDSParams.N) : Fintype (PSCStorage hp F n) :=
  Fintype.ofEquiv (PSCPrimaryVec hp F × (¬ n.1 < hp.toRDCDSParams.S → PSCSecondaryVec hp F))
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun s ↦ (s.stor₁, s.stor₂), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `Nonempty` instance on `PSCStorage`. -/
instance instNonemptyPSCStorage (hp : PSCParams) (F : Type u) [Nonempty F]
    (n : Fin hp.toRDCDSParams.N) : Nonempty (PSCStorage hp F n) :=
  ⟨⟨Classical.arbitrary _, fun _ ↦ Classical.arbitrary _⟩⟩

/-- Discrete `MeasurableSpace` instance on `PSCStorage`. -/
instance instMeasurableSpacePSCStorage (hp : PSCParams) (F : Type u)
    (n : Fin hp.toRDCDSParams.N) : MeasurableSpace (PSCStorage hp F n) := ⊤

/-- Singleton measurability on `PSCStorage`. -/
instance instMeasurableSingletonClassPSCStorage (hp : PSCParams) (F : Type u)
    (n : Fin hp.toRDCDSParams.N) : MeasurableSingletonClass (PSCStorage hp F n) := ⟨fun _ ↦ trivial⟩

/-- Measurable primary noise tuple type for `PSCParams`. -/
abbrev PSCNoise₁Raw (hp : PSCParams) (F : Type u) :=
  ∀ j : Fin hp.G₁, Fin hp.toRDCDSParams.omega → Fin (hp.γ j) → F

/-- Measurable secondary noise tuple type for `PSCParams`. -/
abbrev PSCNoise₂Raw (hp : PSCParams) (F : Type u) :=
  Fin hp.P → ∀ k : Fin hp.G₂, Fin hp.toRDCDSParams.omega → Fin (hp.γ' k) → F

/-- State-randomness space `(W, (Z₁, Z₂))` for `PSCParams`. -/
abbrev PSCStateSpace (hp : PSCParams) (F : Type u) :=
  (Fin hp.toRDCDSParams.L → F) × (PSCNoise₁Raw hp F × PSCNoise₂Raw hp F)

/-- Converts raw primary noise `PSCNoise₁Raw` to matrix family `FullNoise₁`. -/
def toFullNoise₁ (hp : PSCParams) {F : Type u} (Z₁ : PSCNoise₁Raw hp F) :
    FullNoise₁ hp F := fun j ↦ Matrix.of (Z₁ j)

/-- Converts raw secondary noise `PSCNoise₂Raw` to matrix family `FullNoise₂`. -/
def toFullNoise₂ (hp : PSCParams) {F : Type u} (Z₂ : PSCNoise₂Raw hp F) :
    FullNoise₂ hp F := fun i k ↦ Matrix.of (Z₂ i k)

/-- Extracts raw primary noise `PSCNoise₁Raw` from `FullNoise₁`. -/
def ofFullNoise₁ (hp : PSCParams) {F : Type u} (Z₁ : FullNoise₁ hp F) :
    PSCNoise₁Raw hp F := fun j r c ↦ Z₁ j r c

/-- Extracts raw secondary noise `PSCNoise₂Raw` from `FullNoise₂`. -/
def ofFullNoise₂ (hp : PSCParams) {F : Type u} (Z₂ : FullNoise₂ hp F) :
    PSCNoise₂Raw hp F := fun i k r c ↦ Z₂ i k r c

/-- Left-inverse identity `toFullNoise₁ (ofFullNoise₁ Z₁) = Z₁`. -/
@[simp] lemma toFullNoise₁_ofFullNoise₁ (hp : PSCParams) {F : Type u} (Z₁ : FullNoise₁ hp F) :
    toFullNoise₁ hp (ofFullNoise₁ hp Z₁) = Z₁ := rfl

/-- Left-inverse identity `toFullNoise₂ (ofFullNoise₂ Z₂) = Z₂`. -/
@[simp] lemma toFullNoise₂_ofFullNoise₂ (hp : PSCParams) {F : Type u} (Z₂ : FullNoise₂ hp F) :
    toFullNoise₂ hp (ofFullNoise₂ hp Z₂) = Z₂ := rfl

/-- Right-inverse identity `ofFullNoise₁ (toFullNoise₁ Z₁) = Z₁`. -/
@[simp] lemma ofFullNoise₁_toFullNoise₁ (hp : PSCParams) {F : Type u} (Z₁ : PSCNoise₁Raw hp F) :
    ofFullNoise₁ hp (toFullNoise₁ hp Z₁) = Z₁ := rfl

/-- Right-inverse identity `ofFullNoise₂ (toFullNoise₂ Z₂) = Z₂`. -/
@[simp] lemma ofFullNoise₂_toFullNoise₂ (hp : PSCParams) {F : Type u} (Z₂ : PSCNoise₂Raw hp F) :
    ofFullNoise₂ hp (toFullNoise₂ hp Z₂) = Z₂ := rfl

/-- Additivity of `toFullNoise₁`. -/
lemma toFullNoise₁_add (hp : PSCParams) {F : Type u} [Add F] (Z₁ Z₁' : PSCNoise₁Raw hp F) :
    toFullNoise₁ hp (Z₁ + Z₁') = toFullNoise₁ hp Z₁ + toFullNoise₁ hp Z₁' := rfl

/-- Additivity of `toFullNoise₂`. -/
lemma toFullNoise₂_add (hp : PSCParams) {F : Type u} [Add F] (Z₂ Z₂' : PSCNoise₂Raw hp F) :
    toFullNoise₂ hp (Z₂ + Z₂') = toFullNoise₂ hp Z₂ + toFullNoise₂ hp Z₂' := rfl

/-- Cardinality of `PSCPrimaryVec hp F` equals `|F| ^ L'`. -/
lemma card_PSCPrimaryVec (hp : PSCParams) (F : Type u) [Fintype F] :
    Fintype.card (PSCPrimaryVec hp F) = (Fintype.card F) ^ hp.L' := by
  change Fintype.card (∀ j : Fin hp.G₁, Fin (hp.γ j) → F) = _
  rw [card_pi_fin_fun, hp.sum_γ_eq_L']

/-- Cardinality of constrained server storage `PSCStorage hp F n` (`n < S`) equals `|F| ^ L'`. -/
lemma card_PSCStorage_of_lt (hp : PSCParams) (F : Type u) [Fintype F]
    {n : Fin hp.toRDCDSParams.N} (hn : n.1 < hp.toRDCDSParams.S) :
    Fintype.card (PSCStorage hp F n) = (Fintype.card F) ^ hp.L' := by
  have heq : PSCStorage hp F n ≃ PSCPrimaryVec hp F :=
    { toFun := PSCStorage.stor₁
      invFun := fun v ↦ ⟨v, fun h ↦ absurd hn h⟩
      left_inv := fun s ↦ by ext <;> [rfl; exact absurd hn ‹_›]
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq, card_PSCPrimaryVec]

/-- Cardinality of `PSCSecondaryVec hp F` equals `|F| ^ (P * L')`. -/
lemma card_PSCSecondaryVec (hp : PSCParams) (F : Type u) [Fintype F] :
    Fintype.card (PSCSecondaryVec hp F) = (Fintype.card F) ^ (hp.P * hp.L') := by
  change Fintype.card (Fin hp.P → ∀ k : Fin hp.G₂, Fin (hp.γ' k) → F) = _
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    card_pi_fin_fun, hp.sum_γ'_eq_L', ← pow_mul, mul_comm]

/-- Cardinality of unconstrained server storage `PSCStorage hp F n` (`S ≤ n`) equals
`|F| ^ ((K_c - S) * L')`. -/
lemma card_PSCStorage_of_ge (hp : PSCParams) (F : Type u) [Fintype F]
    {n : Fin hp.toRDCDSParams.N} (hn : hp.toRDCDSParams.S ≤ n.1) :
    Fintype.card (PSCStorage hp F n) =
      (Fintype.card F) ^ ((hp.toRDCDSParams.K_c - hp.toRDCDSParams.S) * hp.L') := by
  have hnot : ¬ n.1 < hp.toRDCDSParams.S := not_lt.2 hn
  have heq : PSCStorage hp F n ≃ PSCPrimaryVec hp F × PSCSecondaryVec hp F :=
    { toFun := fun s ↦ (s.stor₁, s.stor₂ hnot)
      invFun := fun p ↦ ⟨p.1, fun _ ↦ p.2⟩
      left_inv := fun s ↦ by ext <;> rfl
      right_inv := fun _ ↦ rfl }
  have hP : 1 + hp.P = hp.toRDCDSParams.K_c - hp.toRDCDSParams.S := by
    rw [hp.P_def]; have := hp.hSKc; omega
  rw [Fintype.card_congr heq, Fintype.card_prod, card_PSCPrimaryVec, card_PSCSecondaryVec,
    ← pow_add, ← hP, add_mul, one_mul]

/-- Encodes `(W, Z₁, Z₂)` into server `n`'s storage alphabet `PSCStorage hp F n`. -/
def pscEncodeStor (hp : PSCParams) {B : ℕ} {F : Type u} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    (W : Fin hp.toRDCDSParams.L → F) (Z₁ : PSCNoise₁Raw hp F) (Z₂ : PSCNoise₂Raw hp F)
    (n : Fin hp.toRDCDSParams.N) : PSCStorage hp F n where
  stor₁ := pscStor₁ hp cn hB (W ∘ Fin.cast hL.symm) (toFullNoise₁ hp Z₁) n
  stor₂ := fun _ ↦ pscStor₂ hp cn hB (W ∘ Fin.cast hL.symm) (toFullNoise₁ hp Z₁)
    (toFullNoise₂ hp Z₂) n

/-- Primary storage projection of `pscEncodeStor`. -/
lemma pscEncodeStor_stor₁ (hp : PSCParams) {B : ℕ} {F : Type u} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    (W : Fin hp.toRDCDSParams.L → F) (Z₁ : PSCNoise₁Raw hp F) (Z₂ : PSCNoise₂Raw hp F)
    (n : Fin hp.toRDCDSParams.N) :
    (pscEncodeStor hp cn hB hL W Z₁ Z₂ n).stor₁ =
      pscStor₁ hp cn hB (W ∘ Fin.cast hL.symm) (toFullNoise₁ hp Z₁) n := rfl

/-- Secondary storage projection of `pscEncodeStor`. -/
lemma pscEncodeStor_stor₂ (hp : PSCParams) {B : ℕ} {F : Type u} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    (W : Fin hp.toRDCDSParams.L → F) (Z₁ : PSCNoise₁Raw hp F) (Z₂ : PSCNoise₂Raw hp F)
    (n : Fin hp.toRDCDSParams.N) (h : ¬ n.1 < hp.toRDCDSParams.S) :
    (pscEncodeStor hp cn hB hL W Z₁ Z₂ n).stor₂ h =
      pscStor₂ hp cn hB (W ∘ Fin.cast hL.symm) (toFullNoise₁ hp Z₁)
        (toFullNoise₂ hp Z₂) n := rfl

private lemma psc_recover_apply (hp : PSCParams) {B : ℕ} {F : Type u} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    (ℛ : Finset (Fin hp.toRDCDSParams.N)) (hℛ : hp.toRDCDSParams.R_r ≤ ℛ.card) :
    ∃ dec : (∀ _ : ℛ, PSCStorage hp F _) → (Fin hp.toRDCDSParams.L → F),
      ∀ (W : Fin hp.toRDCDSParams.L → F) (Z₁ : PSCNoise₁Raw hp F) (Z₂ : PSCNoise₂Raw hp F),
        dec (fun n ↦ pscEncodeStor hp cn hB hL W Z₁ Z₂ n.1) = W := by
  obtain ⟨dec₀, hdec₀⟩ := pscGen_recover_of_card_ge hp cn hB ℛ hℛ
  refine ⟨fun s ↦ (dec₀ (fun n ↦ (s n).stor₁)
    (fun n ↦ (s n.1).stor₂ (not_lt.2 n.2))) ∘ Fin.cast hL, fun W Z₁ Z₂ ↦ ?_⟩
  ext idx
  change dec₀ (fun n ↦ pscStor₁ hp cn hB (W ∘ Fin.cast hL.symm) (toFullNoise₁ hp Z₁) n)
    (fun n ↦ pscStor₂ hp cn hB (W ∘ Fin.cast hL.symm) (toFullNoise₁ hp Z₁)
      (toFullNoise₂ hp Z₂) n.1)
    (Fin.cast hL idx) = W idx
  rw [hdec₀]; simp

/-- Constructs a valid `StorageState` from any uniformly distributed `(W, (Z₁, Z₂))` on
`PSCStateSpace hp F`. -/
def pscStorageState (hp : PSCParams) {B : ℕ} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → (Fin hp.toRDCDSParams.L → F)) (Z₁ : Ω → PSCNoise₁Raw hp F)
    (Z₂ : Ω → PSCNoise₂Raw hp F)
    (hmeas : Measurable (fun ω ↦ (W ω, (Z₁ ω, Z₂ ω))))
    (hunif : P.map (fun ω ↦ (W ω, (Z₁ ω, Z₂ ω))) =
      (PMF.uniformFintype (PSCStateSpace hp F)).toMeasure) :
    StorageState hp.toRDCDSParams F Ω P (PSCStorage hp F) where
  msg := W
  stor n ω := pscEncodeStor hp cn hB hL (W ω) (Z₁ ω) (Z₂ ω) n
  measurable_msg := measurable_fst.comp hmeas
  measurable_stor n := (measurable_of_finite_singleton
    (fun st : PSCStateSpace hp F ↦ pscEncodeStor hp cn hB hL st.1 st.2.1 st.2.2 n)).comp hmeas
  unif_msg := (indepFun_of_map_prod_eq_uniformFintype
    (measurable_fst.comp hmeas).aemeasurable
    (measurable_snd.comp hmeas).aemeasurable hunif).1
  recover ℛ hℛ := by
    obtain ⟨dec, hdec⟩ := psc_recover_apply hp cn hB hL ℛ (by omega)
    have hcomp : W = dec ∘ (fun ω (n : ℛ) ↦ pscEncodeStor hp cn hB hL (W ω) (Z₁ ω) (Z₂ ω) n.1) := by
      funext ω; exact (hdec (W ω) (Z₁ ω) (Z₂ ω)).symm
    have hstor_meas : Measurable (fun ω (n : ℛ) ↦
        pscEncodeStor hp cn hB hL (W ω) (Z₁ ω) (Z₂ ω) n.1) :=
      (measurable_of_finite_singleton
        (fun st : PSCStateSpace hp F ↦ fun n : ℛ ↦
          pscEncodeStor hp cn hB hL st.1 st.2.1 st.2.2 n.1)).comp hmeas
    exact (congrArg (fun f ↦ condEntropyRVReal f _ P) hcomp).trans
      (condEntropyRVReal_comp_self (measurable_of_finite_singleton dec) hstor_meas.aemeasurable)
  storageBound n hn := by
    have hle := qaryEntropyRV_le_nat_of_card_eq_pow
      (fun ω ↦ pscEncodeStor hp cn hB hL (W ω) (Z₁ ω) (Z₂ ω) n) P (card_PSCStorage_of_lt hp F hn)
    rw [qaryEntropyRV_def] at hle
    refine hle.trans (le_of_eq ?_)
    have hKc_pos : (0 : ℝ) < hp.toRDCDSParams.K_c := by exact_mod_cast hp.toRDCDSParams.Kc_pos
    have hmul : (hp.toRDCDSParams.K_c : ℝ) * (hp.L' : ℝ) = (hp.toRDCDSParams.L : ℝ) := by
      rw [hL, ← hp.Kc_mul_L']; push_cast; rfl
    rw [← hmul, mul_div_cancel_left₀ _ hKc_pos.ne']

/-- Unconstrained server storage cost bound: every unconstrained server (`S ≤ n`) in
`pscStorageState` stores at most `(1 - S / K_c) * L` `q`-ary units. -/
theorem pscStorageState_unconstrained_storageBound (hp : PSCParams) {B : ℕ} {F : Type u}
    [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → (Fin hp.toRDCDSParams.L → F)) (Z₁ : Ω → PSCNoise₁Raw hp F)
    (Z₂ : Ω → PSCNoise₂Raw hp F)
    (hmeas : Measurable (fun ω ↦ (W ω, (Z₁ ω, Z₂ ω))))
    (hunif : P.map (fun ω ↦ (W ω, (Z₁ ω, Z₂ ω))) =
      (PMF.uniformFintype (PSCStateSpace hp F)).toMeasure)
    {n : Fin hp.toRDCDSParams.N} (hn : hp.toRDCDSParams.S ≤ n.1) :
    shannonEntropyRVReal ((pscStorageState hp cn hB hL P W Z₁ Z₂ hmeas hunif).stor n) P /
        Real.log (Fintype.card F) ≤
      (1 - (hp.toRDCDSParams.S : ℝ) / hp.toRDCDSParams.K_c) * hp.toRDCDSParams.L := by
  have hle := qaryEntropyRV_le_nat_of_card_eq_pow
    ((pscStorageState hp cn hB hL P W Z₁ Z₂ hmeas hunif).stor n) P
    (card_PSCStorage_of_ge hp F hn)
  rw [qaryEntropyRV_def] at hle
  refine hle.trans (le_of_eq ?_)
  have hKc_pos : (0 : ℝ) < hp.toRDCDSParams.K_c := by exact_mod_cast hp.toRDCDSParams.Kc_pos
  have hmul : (hp.toRDCDSParams.K_c : ℝ) * (hp.L' : ℝ) = (hp.toRDCDSParams.L : ℝ) := by
    rw [hL, ← hp.Kc_mul_L']; push_cast; rfl
  rw [Nat.cast_mul, Nat.cast_sub hp.hSKc.le, ← hmul]
  field_simp

/-- Every `pscStorageState` satisfies `p.omega`-security (`I(stor(𝒳); msg) = 0` for all `𝒳` of
size `p.omega`). -/
theorem pscStorageState_omega_secure (hp : PSCParams) {B : ℕ} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → (Fin hp.toRDCDSParams.L → F)) (Z₁ : Ω → PSCNoise₁Raw hp F)
    (Z₂ : Ω → PSCNoise₂Raw hp F)
    (hmeas : Measurable (fun ω ↦ (W ω, (Z₁ ω, Z₂ ω))))
    (hunif : P.map (fun ω ↦ (W ω, (Z₁ ω, Z₂ ω))) =
      (PMF.uniformFintype (PSCStateSpace hp F)).toMeasure)
    (𝒳 : Finset (Fin hp.toRDCDSParams.N)) (h𝒳 : 𝒳.card = hp.toRDCDSParams.omega) :
    mutualInfoRV
      (fun ω (n : 𝒳) ↦ (pscStorageState hp cn hB hL P W Z₁ Z₂ hmeas hunif).stor n.1 ω)
      (pscStorageState hp cn hB hL P W Z₁ Z₂ hmeas hunif).msg P = 0 := by
  let Obs₁ := ∀ j : Fin hp.G₁, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ j)) F
  let Obs₂ := Fin hp.P → ∀ k : Fin hp.G₂, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ' k)) F
  let φ : (Fin hp.toRDCDSParams.L → F) → PSCNoise₁Raw hp F × PSCNoise₂Raw hp F → Obs₁ × Obs₂ :=
    fun W₀ Z ↦
      ((fun j ↦ (pscC₁ hp cn hB).submatrix (𝒳.orderEmbOfFin h𝒳) id *
          pscGen₁ hp (W₀ ∘ Fin.cast hL.symm) (toFullNoise₁ hp Z.1) j),
       (fun i k ↦ (pscC₂ hp cn hB).submatrix (𝒳.orderEmbOfFin h𝒳) id *
          pscGen₂ hp (W₀ ∘ Fin.cast hL.symm) (toFullNoise₁ hp Z.1) (toFullNoise₂ hp Z.2) i k))
  have hφ_bij : ∀ W₀, Function.Bijective (φ W₀) := fun W₀ ↦ by
    have hf : Function.Bijective (fun Z₁₀ : PSCNoise₁Raw hp F ↦ fun j : Fin hp.G₁ ↦
        (pscC₁ hp cn hB).submatrix (𝒳.orderEmbOfFin h𝒳) id *
          pscGen₁ hp (W₀ ∘ Fin.cast hL.symm) (toFullNoise₁ hp Z₁₀) j) := by
      have h1 := scGen_noise_bijective_of_card_omega hp.spec₁ hp.toRDCDSParams.omega
        hp.spec₁_β (pscC₁ hp cn hB)
        (fun hr hc ↦ isUnit_cauchyC_castLE_submatrix cn hB hr hc) 𝒳 h𝒳 (W₀ ∘ Fin.cast hL.symm)
      have heq : (fun Z₁₀ : PSCNoise₁Raw hp F ↦ fun j : Fin hp.G₁ ↦
          (pscC₁ hp cn hB).submatrix (𝒳.orderEmbOfFin h𝒳) id *
            pscGen₁ hp (W₀ ∘ Fin.cast hL.symm) (toFullNoise₁ hp Z₁₀) j) =
          (fun Z₁ : ScFullNoise hp.spec₁ F ↦ fun j : Fin hp.spec₁.G ↦
            (pscC₁ hp cn hB).submatrix (𝒳.orderEmbOfFin h𝒳) id *
              scGen hp.spec₁ (W₀ ∘ Fin.cast hL.symm) Z₁ j) ∘
          (fun Z₁₀ : PSCNoise₁Raw hp F ↦ castNoise₁ hp (toFullNoise₁ hp Z₁₀)) := by
        funext Z₁₀ j; rw [pscGen₁_def]; rfl
      rw [heq]
      refine h1.comp ⟨fun a b hab ↦ ?_, fun z ↦ ⟨ofFullNoise₁ hp (uncastNoise₁ hp z), ?_⟩⟩
      · funext j r c
        let j' : Fin hp.spec₁.G := j
        let r' : Fin (hp.spec₁.β j' - hp.spec₁.α j') := ⟨r.1, by rw [hp.spec₁_β j']; omega⟩
        let c' : Fin (hp.spec₁.γ j') := c
        have h := congrFun (congrFun (congrFun hab j') r') c'
        have ha : castNoise₁ hp (toFullNoise₁ hp a) j' r' c' = a j r c :=
          (castNoise₁_apply hp (toFullNoise₁ hp a) j' r' c').trans rfl
        have hb : castNoise₁ hp (toFullNoise₁ hp b) j' r' c' = b j r c :=
          (castNoise₁_apply hp (toFullNoise₁ hp b) j' r' c').trans rfl
        exact ha.symm.trans (h.trans hb)
      · dsimp only; rw [toFullNoise₁_ofFullNoise₁, castNoise₁_uncastNoise₁]
    have hg : ∀ Z₁₀ : PSCNoise₁Raw hp F,
        Function.Bijective (fun Z₂₀ : PSCNoise₂Raw hp F ↦ fun i : Fin hp.P ↦ fun k : Fin hp.G₂ ↦
          (pscC₂ hp cn hB).submatrix (𝒳.orderEmbOfFin h𝒳) id *
            pscGen₂ hp (W₀ ∘ Fin.cast hL.symm)
              (toFullNoise₁ hp Z₁₀) (toFullNoise₂ hp Z₂₀) i k) := by
      intro Z₁₀
      have hfun : (fun Z₂₀ : PSCNoise₂Raw hp F ↦ fun i : Fin hp.P ↦ fun k : Fin hp.G₂ ↦
            (pscC₂ hp cn hB).submatrix (𝒳.orderEmbOfFin h𝒳) id *
              pscGen₂ hp (W₀ ∘ Fin.cast hL.symm)
                (toFullNoise₁ hp Z₁₀) (toFullNoise₂ hp Z₂₀) i k) =
          (fun Z₂₀ : PSCNoise₂Raw hp F ↦ fun i : Fin hp.P ↦ fun k : Fin hp.G₂ ↦
            (pscC₂ hp cn hB).submatrix (𝒳.orderEmbOfFin h𝒳) id *
              scGen hp.spec₂ (reencodedMsg hp (W₀ ∘ Fin.cast hL.symm) (toFullNoise₁ hp Z₁₀) i)
                (castNoise₂ hp (fun k' ↦ Matrix.of (Z₂₀ i k'))) k) := by
        funext Z₂₀ i k; rw [pscGen₂_def]; rfl
      rw [hfun]
      refine bijective_pi_gen (f := fun i (Z₂ᵢ : ∀ k : Fin hp.G₂,
          Fin hp.toRDCDSParams.omega → Fin (hp.γ' k) → F) ↦
          fun k : Fin hp.G₂ ↦ (pscC₂ hp cn hB).submatrix (𝒳.orderEmbOfFin h𝒳) id *
            scGen hp.spec₂ (reencodedMsg hp (W₀ ∘ Fin.cast hL.symm) (toFullNoise₁ hp Z₁₀) i)
              (castNoise₂ hp (fun k' ↦ Matrix.of (Z₂ᵢ k'))) k) fun i ↦ ?_
      have h2 := scGen_noise_bijective_of_card_omega hp.spec₂ hp.toRDCDSParams.omega
        hp.spec₂_β (pscC₂ hp cn hB)
        (fun hr hc ↦ isUnit_cauchyC_castLE_submatrix cn (hp.β'_zero_le_β_zero.trans hB) hr hc)
        𝒳 h𝒳 (reencodedMsg hp (W₀ ∘ Fin.cast hL.symm) (toFullNoise₁ hp Z₁₀) i)
      have hinner : Function.Bijective (fun (Z₂ᵢ : ∀ k : Fin hp.G₂,
          Fin hp.toRDCDSParams.omega → Fin (hp.γ' k) → F) ↦
          castNoise₂ hp (fun k' ↦ Matrix.of (Z₂ᵢ k'))) := by
        refine ⟨fun a b hab ↦ ?_, fun z ↦ ⟨fun k r c ↦ uncastNoise₂ hp z k r c, ?_⟩⟩
        · funext k r c
          let k' : Fin hp.spec₂.G := k
          let r' : Fin (hp.spec₂.β k' - hp.spec₂.α k') := ⟨r.1, by rw [hp.spec₂_β k']; omega⟩
          let c' : Fin (hp.spec₂.γ k') := c
          have h := congrFun (congrFun (congrFun hab k') r') c'
          have ha : castNoise₂ hp (fun m ↦ Matrix.of (a m)) k' r' c' = a k r c :=
            (castNoise₂_apply hp (fun m ↦ Matrix.of (a m)) k' r' c').trans rfl
          have hb : castNoise₂ hp (fun m ↦ Matrix.of (b m)) k' r' c' = b k r c :=
            (castNoise₂_apply hp (fun m ↦ Matrix.of (b m)) k' r' c').trans rfl
          exact ha.symm.trans (h.trans hb)
        · exact castNoise₂_uncastNoise₂ hp z
      exact h2.comp hinner
    exact bijective_triangular_gen hf hg
  have hW_meas : Measurable W := measurable_fst.comp hmeas
  have hZ_meas : Measurable (fun ω ↦ (Z₁ ω, Z₂ ω)) := measurable_snd.comp hmeas
  have hW_unif : P.map W = (PMF.uniformFintype (Fin hp.toRDCDSParams.L → F)).toMeasure :=
    (indepFun_of_map_prod_eq_uniformFintype hW_meas.aemeasurable hZ_meas.aemeasurable hunif).1
  have hmap_WZ : P.map (fun ω ↦ (W ω, (Z₁ ω, Z₂ ω))) =
      (P.map W).prod (PMF.uniformFintype (PSCNoise₁Raw hp F × PSCNoise₂Raw hp F)).toMeasure := by
    rw [hW_unif, hunif, uniformFintype_toMeasure_prod]
  let _ : MeasurableSpace (Obs₁ × Obs₂) := ⊤
  let _ : MeasurableSingletonClass (Obs₁ × Obs₂) := ⟨fun _ ↦ trivial⟩
  obtain ⟨_, _, hIW⟩ := indepFun_of_bij_uniform hW_meas.aemeasurable hZ_meas.aemeasurable
    hmap_WZ hφ_bij (measurable_of_finite_singleton (fun p : PSCStateSpace hp F ↦ φ p.1 p.2))
  let extract : Obs₁ × Obs₂ → (∀ n : 𝒳, PSCStorage hp F n.1) := fun obs n ↦
    let idx := (𝒳.orderIsoOfFin h𝒳).symm n
    ⟨fun j col ↦ obs.1 j idx col, fun _ i k col ↦ obs.2 i k idx col⟩
  have hextract_eq : (fun ω (n : 𝒳) ↦
        (pscStorageState hp cn hB hL P W Z₁ Z₂ hmeas hunif).stor n.1 ω) =
      fun ω ↦ extract (φ (W ω) (Z₁ ω, Z₂ ω)) := by
    funext ω n
    have hidx : 𝒳.orderEmbOfFin h𝒳 ((𝒳.orderIsoOfFin h𝒳).symm n) = n.1 :=
      congrArg Subtype.val ((𝒳.orderIsoOfFin h𝒳).apply_symm_apply n)
    refine PSCStorage.ext ?_ ?_
    · funext j col; change pscStor₁ hp cn hB (W ω ∘ Fin.cast hL.symm)
        (toFullNoise₁ hp (Z₁ ω)) n.1 j col = _
      rw [pscStor₁_def]; dsimp only [extract, φ]; rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.submatrix_apply, id_eq, hidx]
    · funext _ i k col; change pscStor₂ hp cn hB (W ω ∘ Fin.cast hL.symm)
        (toFullNoise₁ hp (Z₁ ω)) (toFullNoise₂ hp (Z₂ ω)) n.1 i k col = _
      rw [pscStor₂_def]; dsimp only [extract, φ]; rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.submatrix_apply, id_eq, hidx]
  change mutualInfoRV (fun ω (n : 𝒳) ↦
      (pscStorageState hp cn hB hL P W Z₁ Z₂ hmeas hunif).stor n.1 ω) W P = 0
  rw [hextract_eq]
  have hφ_meas : Measurable (fun ω ↦ φ (W ω) (Z₁ ω, Z₂ ω)) :=
    (measurable_of_finite_singleton (fun p : PSCStateSpace hp F ↦ φ p.1 p.2)).comp hmeas
  have hstor_meas : Measurable (fun ω ↦ extract (φ (W ω) (Z₁ ω, Z₂ ω))) :=
    (measurable_of_finite_singleton extract).comp hφ_meas
  rw [mutualInfoRV_comm hstor_meas.aemeasurable hW_meas.aemeasurable]
  exact mutualInfoRV_comp_right_eq_zero hW_meas.aemeasurable hφ_meas.aemeasurable
    (measurable_of_finite_singleton extract) hIW

/-- Download alphabet at server `n` in heterogeneous Read Case 2. -/
@[ext]
structure PSCReadCase2Dl (hp : PSCParams) (F : Type u) (J₁ J₂ : ℕ) (hJ₂ : J₂ ≤ hp.G₂)
    (n : Fin hp.toRDCDSParams.N) : Type u where
  /-- Downloaded primary staircase blocks. -/
  dl₁ : PSCPrimaryVec hp F
  /-- Downloaded secondary staircase blocks (present at unconstrained servers `S ≤ n`). -/
  dl₂ : ¬ n.1 < hp.toRDCDSParams.S →
    (Fin J₁ → ∀ k : Fin J₂, Fin (hp.γ' ⟨k.1, k.2.trans_le hJ₂⟩) → F)

/-- `Fintype` instance on `PSCReadCase2Dl`. -/
instance instFintypePSCReadCase2Dl (hp : PSCParams) (F : Type u) [Fintype F]
    (J₁ J₂ : ℕ) (hJ₂ : J₂ ≤ hp.G₂) (n : Fin hp.toRDCDSParams.N) :
    Fintype (PSCReadCase2Dl hp F J₁ J₂ hJ₂ n) :=
  Fintype.ofEquiv (PSCPrimaryVec hp F × (¬ n.1 < hp.toRDCDSParams.S →
      (Fin J₁ → ∀ k : Fin J₂, Fin (hp.γ' ⟨k.1, k.2.trans_le hJ₂⟩) → F)))
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun d ↦ (d.dl₁, d.dl₂), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `Nonempty` instance on `PSCReadCase2Dl`. -/
instance instNonemptyPSCReadCase2Dl (hp : PSCParams) (F : Type u) [Nonempty F]
    (J₁ J₂ : ℕ) (hJ₂ : J₂ ≤ hp.G₂) (n : Fin hp.toRDCDSParams.N) :
    Nonempty (PSCReadCase2Dl hp F J₁ J₂ hJ₂ n) :=
  ⟨⟨Classical.arbitrary _, fun _ ↦ Classical.arbitrary _⟩⟩

/-- Discrete `MeasurableSpace` instance on `PSCReadCase2Dl`. -/
instance instMeasurableSpacePSCReadCase2Dl (hp : PSCParams) (F : Type u)
    (J₁ J₂ : ℕ) (hJ₂ : J₂ ≤ hp.G₂) (n : Fin hp.toRDCDSParams.N) :
    MeasurableSpace (PSCReadCase2Dl hp F J₁ J₂ hJ₂ n) := ⊤

/-- Singleton measurability on `PSCReadCase2Dl`. -/
instance instMeasurableSingletonClassPSCReadCase2Dl (hp : PSCParams) (F : Type u)
    (J₁ J₂ : ℕ) (hJ₂ : J₂ ≤ hp.G₂) (n : Fin hp.toRDCDSParams.N) :
    MeasurableSingletonClass (PSCReadCase2Dl hp F J₁ J₂ hJ₂ n) := ⟨fun _ ↦ trivial⟩

private lemma psc_read_case1_sum_γ (hp : PSCParams) (D : Finset (Fin hp.toRDCDSParams.N))
    (hCase : D.card + hp.toRDCDSParams.omega + hp.toRDCDSParams.K_c ≤ hp.toRDCDSParams.N)
    (hJ₁ : hp.α₁ - (hp.toRDCDSParams.N - hp.toRDCDSParams.omega) + D.card + 1 ≤ hp.G₁) :
    ∑ j : Fin (hp.α₁ - (hp.toRDCDSParams.N - hp.toRDCDSParams.omega) + D.card + 1),
      hp.γ ⟨j.1, j.2.trans_le hJ₁⟩ =
      hp.canonicalL / (hp.toRDCDSParams.N - hp.toRDCDSParams.omega - D.card) := by
  let J₁ := hp.α₁ - (hp.toRDCDSParams.N - hp.toRDCDSParams.omega) + D.card + 1
  have hJ₁_pos : 0 < J₁ := Nat.succ_pos _
  let last : Fin hp.G₁ := ⟨J₁ - 1, by omega⟩
  have hsum : ∑ j : Fin J₁, hp.γ ⟨j.1, j.2.trans_le hJ₁⟩ =
      ∑ r : Fin (last.1 + 1), hp.γ ⟨r.1, by omega⟩ :=
    Fintype.sum_equiv (finCongr (by dsimp [last]; omega)) _ _ (fun _ ↦ rfl)
  have hα_last : hp.α last = hp.toRDCDSParams.N - hp.toRDCDSParams.omega - D.card := by
    have := hp.N_sub_omega_le_α₁
    rw [hp.α_def]; dsimp [last, J₁]; omega
  rw [hsum, hp.sum_γ_eq_lam last, hp.lam_def, hα_last]

private lemma psc_read_case1_dvd (hp : PSCParams) (D : Finset (Fin hp.toRDCDSParams.N))
    (hCase : D.card + hp.toRDCDSParams.omega + hp.toRDCDSParams.K_c ≤ hp.toRDCDSParams.N)
    (hJ₁ : hp.α₁ - (hp.toRDCDSParams.N - hp.toRDCDSParams.omega) + D.card + 1 ≤ hp.G₁) :
    (hp.toRDCDSParams.N - hp.toRDCDSParams.omega - D.card) ∣ hp.canonicalL := by
  let J₁ := hp.α₁ - (hp.toRDCDSParams.N - hp.toRDCDSParams.omega) + D.card + 1
  have hJ₁_pos : 0 < J₁ := Nat.succ_pos _
  let last : Fin hp.G₁ := ⟨J₁ - 1, by omega⟩
  have hα_last : hp.α last = hp.toRDCDSParams.N - hp.toRDCDSParams.omega - D.card := by
    have := hp.N_sub_omega_le_α₁
    rw [hp.α_def]; dsimp [last, J₁]; omega
  rw [← hα_last]; exact hp.α_dvd_canonicalL last

private lemma psc_read_case2_sum_γ' (hp : PSCParams) (D : Finset (Fin hp.toRDCDSParams.N))
    (hJ₂ : hp.α'₁ - (hp.toRDCDSParams.N - hp.toRDCDSParams.S - hp.toRDCDSParams.omega) +
      (D.filter fun n : Fin hp.toRDCDSParams.N ↦ hp.toRDCDSParams.S ≤ n.1).card + 1 ≤ hp.G₂) :
    let D₁ := D.filter fun n : Fin hp.toRDCDSParams.N ↦ hp.toRDCDSParams.S ≤ n.1
    ∑ k : Fin (hp.α'₁ - (hp.toRDCDSParams.N - hp.toRDCDSParams.S - hp.toRDCDSParams.omega) +
        D₁.card + 1), hp.γ' ⟨k.1, k.2.trans_le hJ₂⟩ =
      hp.L' / (hp.toRDCDSParams.N - hp.toRDCDSParams.S - hp.toRDCDSParams.omega - D₁.card) := by
  intro D₁
  let J₂ := hp.α'₁ - (hp.toRDCDSParams.N - hp.toRDCDSParams.S - hp.toRDCDSParams.omega) +
    D₁.card + 1
  have hJ₂_pos : 0 < J₂ := Nat.succ_pos _
  have hG₂ := hp.G₂_def
  have := hp.N_sub_S_sub_omega_le_α'₁; have := hp.omega_eq; have := hp.hSRr
  have := hp.toRDCDSParams.hRr_le
  have : D₁.card ≤ D.card := Finset.card_filter_le _ _
  let last : Fin hp.G₂ := ⟨J₂ - 1, by dsimp only [J₂, D₁] at *; omega⟩
  have hsum : ∑ k : Fin J₂, hp.γ' ⟨k.1, k.2.trans_le hJ₂⟩ =
      ∑ r : Fin (last.1 + 1), hp.γ' ⟨r.1, by omega⟩ :=
    Fintype.sum_equiv (finCongr (by dsimp [last]; omega)) _ _ (fun _ ↦ rfl)
  have hα'_last : hp.α' last =
      hp.toRDCDSParams.N - hp.toRDCDSParams.S - hp.toRDCDSParams.omega - D₁.card := by
    rw [hp.α'_def]; dsimp [last, J₂]; omega
  rw [hsum, hp.sum_γ'_eq_lam' last, hp.lam'_def, hα'_last]

private lemma psc_read_case2_dvd (hp : PSCParams) (D : Finset (Fin hp.toRDCDSParams.N))
    (hD : D.card ≤ hp.toRDCDSParams.N - hp.toRDCDSParams.R_r) :
    let D₁ := D.filter fun n : Fin hp.toRDCDSParams.N ↦ hp.toRDCDSParams.S ≤ n.1
    (hp.toRDCDSParams.N - hp.toRDCDSParams.S - hp.toRDCDSParams.omega - D₁.card) ∣ hp.L' := by
  intro D₁
  let J₂ := hp.α'₁ - (hp.toRDCDSParams.N - hp.toRDCDSParams.S - hp.toRDCDSParams.omega) +
    D₁.card + 1
  have hJ₂_pos : 0 < J₂ := Nat.succ_pos _
  have hG₂ := hp.G₂_def
  have := hp.N_sub_S_sub_omega_le_α'₁; have := hp.omega_eq; have := hp.hSRr
  have := hp.toRDCDSParams.hRr_le
  have : D₁.card ≤ D.card := Finset.card_filter_le _ _
  let last : Fin hp.G₂ := ⟨J₂ - 1, by dsimp only [J₂, D₁] at *; omega⟩
  have hα'_last : hp.α' last =
      hp.toRDCDSParams.N - hp.toRDCDSParams.S - hp.toRDCDSParams.omega - D₁.card := by
    rw [hp.α'_def]; dsimp [last, J₂]; omega
  rw [← hα'_last]; exact hp.α'_dvd_L' last

private lemma psc_decode_case1_apply (hp : PSCParams) {B : ℕ} {F : Type u} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    (D : Finset (Fin hp.toRDCDSParams.N))
    (hCase : D.card + hp.toRDCDSParams.omega + hp.toRDCDSParams.K_c ≤ hp.toRDCDSParams.N) :
    let J₁ := hp.α₁ - (hp.toRDCDSParams.N - hp.toRDCDSParams.omega) + D.card + 1
    let Avail := Finset.univ \ D
    ∃ (hJ₁ : J₁ ≤ hp.G₁) (dec₁ : (∀ _ : Avail, ∀ j : Fin J₁,
        Fin (hp.γ ⟨j.1, j.2.trans_le hJ₁⟩) → F) → (Fin hp.toRDCDSParams.L → F)),
      ∀ (W : Fin hp.toRDCDSParams.L → F) (Z₁ : PSCNoise₁Raw hp F) (Z₂ : PSCNoise₂Raw hp F),
        dec₁ (fun n j col ↦ (pscEncodeStor hp cn hB hL W Z₁ Z₂ n.1).stor₁
          ⟨j.1, j.2.trans_le hJ₁⟩ col) = W := by
  intro J₁ Avail
  obtain ⟨hJ₁, dec₀, hdec₀⟩ := pscGen_decode_case1 hp cn hB D hCase
  refine ⟨hJ₁, fun y ↦ (dec₀ (fun j ↦ Matrix.of fun row col ↦
      y ⟨Avail.orderEmbOfFin rfl row, Finset.orderEmbOfFin_mem Avail rfl row⟩ j col)) ∘
    Fin.cast hL, fun W Z₁ Z₂ ↦ ?_⟩
  ext idx; dsimp only [Function.comp_apply]
  have hY : (fun j : Fin J₁ ↦ Matrix.of fun row col ↦
      (pscEncodeStor hp cn hB hL W Z₁ Z₂ (Avail.orderEmbOfFin rfl row)).stor₁
        ⟨j.1, j.2.trans_le hJ₁⟩ col) =
      fun j : Fin J₁ ↦
        (pscC₁ hp cn hB).submatrix (Avail.orderEmbOfFin rfl) id *
          pscGen₁ hp (W ∘ Fin.cast hL.symm) (toFullNoise₁ hp Z₁)
            ⟨j.1, j.2.trans_le hJ₁⟩ := by
    ext j row col; dsimp only [Matrix.of_apply, pscEncodeStor]; rw [pscStor₁_def]; dsimp only
    rw [Matrix.mul_apply, Matrix.mul_apply]; rfl
  rw [hY, pscC₁_def, hdec₀]; simp

private lemma psc_decode_case2_apply (hp : PSCParams) {B : ℕ} {F : Type u} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    (D : Finset (Fin hp.toRDCDSParams.N))
    (hCase : hp.toRDCDSParams.N < D.card + hp.toRDCDSParams.omega + hp.toRDCDSParams.K_c)
    (hD : D.card ≤ hp.toRDCDSParams.N - hp.toRDCDSParams.R_r) :
    let D₁ := D.filter (fun n : Fin hp.toRDCDSParams.N ↦ hp.toRDCDSParams.S ≤ n.1)
    let J₁ := D.card + hp.toRDCDSParams.omega + hp.toRDCDSParams.K_c - hp.toRDCDSParams.N
    let J₂ := hp.α'₁ - (hp.toRDCDSParams.N - hp.toRDCDSParams.S - hp.toRDCDSParams.omega) +
      D₁.card + 1
    let Avail := Finset.univ \ D
    ∃ (hJ₁ : J₁ ≤ hp.P) (hJ₂ : J₂ ≤ hp.G₂)
      (dec₂ : (∀ n : Avail, PSCReadCase2Dl hp F J₁ J₂ hJ₂ n.1) → (Fin hp.toRDCDSParams.L → F)),
      ∀ (W : Fin hp.toRDCDSParams.L → F) (Z₁ : PSCNoise₁Raw hp F) (Z₂ : PSCNoise₂Raw hp F),
        dec₂ (fun n ↦ ⟨(pscEncodeStor hp cn hB hL W Z₁ Z₂ n.1).stor₁,
          fun hn i k col ↦ (pscEncodeStor hp cn hB hL W Z₁ Z₂ n.1).stor₂ hn
            ⟨i.1, i.2.trans_le hJ₁⟩ ⟨k.1, k.2.trans_le hJ₂⟩ col⟩) = W := by
  intro D₁ J₁ J₂ Avail
  obtain ⟨hJ₁, hJ₂, dec₀, hdec₀⟩ := pscGen_decode_case2 hp cn hB D hCase hD
  let Avail₁ := (Finset.univ.filter fun n : Fin hp.toRDCDSParams.N ↦ hp.toRDCDSParams.S ≤ n.1) \ D
  refine ⟨hJ₁, hJ₂, fun y ↦ (dec₀
    (fun j ↦ Matrix.of fun row col ↦
      (y ⟨Avail.orderEmbOfFin rfl row, Finset.orderEmbOfFin_mem Avail rfl row⟩).dl₁ j col)
    (fun i k ↦ Matrix.of fun row col ↦
      let n := Avail₁.orderEmbOfFin rfl row
      have hn_mem : n ∈ Avail₁ := Finset.orderEmbOfFin_mem Avail₁ rfl row
      have hn_avail : n ∈ Avail := Finset.mem_sdiff.2
        ⟨Finset.mem_univ n, (Finset.mem_sdiff.mp hn_mem).2⟩
      have hn_unc : ¬ n.1 < hp.toRDCDSParams.S :=
        not_lt.2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hn_mem).1).2
      (y ⟨n, hn_avail⟩).dl₂ hn_unc i k col)) ∘ Fin.cast hL, fun W Z₁ Z₂ ↦ ?_⟩
  ext idx; dsimp only [Function.comp_apply]
  have hY₁ : (fun j : Fin hp.G₁ ↦ Matrix.of fun row col ↦
      (pscEncodeStor hp cn hB hL W Z₁ Z₂ (Avail.orderEmbOfFin rfl row)).stor₁ j col) =
      fun j : Fin hp.G₁ ↦
        (pscC₁ hp cn hB).submatrix (Avail.orderEmbOfFin rfl) id *
          pscGen₁ hp (W ∘ Fin.cast hL.symm) (toFullNoise₁ hp Z₁) j := by
    ext j row col; dsimp only [Matrix.of_apply, pscEncodeStor]; rw [pscStor₁_def]; dsimp only
    rw [Matrix.mul_apply, Matrix.mul_apply]; rfl
  have hY₂ : (fun (i : Fin J₁) (k : Fin J₂) ↦ Matrix.of fun row col ↦
      (pscEncodeStor hp cn hB hL W Z₁ Z₂ (Avail₁.orderEmbOfFin rfl row)).stor₂
        (not_lt.2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp
          (Finset.orderEmbOfFin_mem Avail₁ rfl row)).1).2)
        ⟨i.1, i.2.trans_le hJ₁⟩ ⟨k.1, k.2.trans_le hJ₂⟩ col) =
      fun (i : Fin J₁) (k : Fin J₂) ↦
        (pscC₂ hp cn hB).submatrix (Avail₁.orderEmbOfFin rfl) id *
          pscGen₂ hp (W ∘ Fin.cast hL.symm) (toFullNoise₁ hp Z₁) (toFullNoise₂ hp Z₂)
            ⟨i.1, i.2.trans_le hJ₁⟩ ⟨k.1, k.2.trans_le hJ₂⟩ := by
    ext i k row col; dsimp only [Matrix.of_apply, pscEncodeStor]; rw [pscStor₂_def]; dsimp only
    rw [Matrix.mul_apply, Matrix.mul_apply]; rfl
  rw [hY₁, hY₂, pscC₁_def, pscC₂_def]
  have hres := congrFun (hdec₀ (W ∘ Fin.cast hL.symm) (toFullNoise₁ hp Z₁) (toFullNoise₂ hp Z₂))
    (Fin.cast hL idx)
  exact hres.trans (congrArg W (Fin.ext rfl))

/-- Achievability of `ReadStep` for `PSCParams`: for any dropout set `D` with `D.card ≤ N - R_r`,
`pscStorageState` supports a `ReadStep` with `r.drop = D` and
`r.downloadCost = minDownloadLP p D`. -/
theorem pscReadStep_exists (hp : PSCParams) {B : ℕ} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → (Fin hp.toRDCDSParams.L → F)) (Z₁ : Ω → PSCNoise₁Raw hp F)
    (Z₂ : Ω → PSCNoise₂Raw hp F)
    (hmeas : Measurable (fun ω ↦ (W ω, (Z₁ ω, Z₂ ω))))
    (hunif : P.map (fun ω ↦ (W ω, (Z₁ ω, Z₂ ω))) =
      (PMF.uniformFintype (PSCStateSpace hp F)).toMeasure)
    (D : Finset (Fin hp.toRDCDSParams.N))
    (hD : D.card ≤ hp.toRDCDSParams.N - hp.toRDCDSParams.R_r) :
    let st := pscStorageState hp cn hB hL P W Z₁ Z₂ hmeas hunif
    ∃ (Download : Fin hp.toRDCDSParams.N → Type u) (_ : ∀ n, Fintype (Download n))
      (_ : ∀ n, MeasurableSpace (Download n)) (_ : ∀ n, MeasurableSingletonClass (Download n))
      (r : ReadStep st st Download),
      r.drop = D ∧ r.downloadCost = minDownloadLP hp.toRDCDSParams D := by
  intro st
  let p := hp.toRDCDSParams
  have hL_pos : (0 : ℝ) < p.L := by exact_mod_cast p.L_pos
  have hKc_pos : (0 : ℝ) < p.K_c := by exact_mod_cast p.Kc_pos
  have hD_le_N : D.card ≤ p.N := by dsimp only [p]; have := hp.toRDCDSParams.hRr_le; omega
  have hAvail_card : (Finset.univ \ D).card = p.N - D.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]
  have hsec : ∀ 𝒳 : Finset (Fin p.N), Disjoint 𝒳 D → 𝒳.card = p.omega →
      mutualInfoRV (fun ω (n : 𝒳) ↦ st.stor n.1 ω) st.msg P = 0 :=
    fun 𝒳 _ h𝒳 ↦ pscStorageState_omega_secure hp cn hB hL P W Z₁ Z₂ hmeas hunif 𝒳 h𝒳
  by_cases hCase : D.card + p.omega + p.K_c ≤ p.N
  · obtain ⟨hJ₁, dec₁, hdec₁⟩ := psc_decode_case1_apply hp cn hB hL D hCase
    let J₁ := hp.α₁ - (p.N - p.omega) + D.card + 1
    let Download : Fin hp.toRDCDSParams.N → Type u :=
      fun _ ↦ ∀ j : Fin J₁, Fin (hp.γ ⟨j.1, j.2.trans_le hJ₁⟩) → F
    let instF : ∀ n, Fintype (Download n) := fun _ ↦ Pi.instFintype
    let instM : ∀ n, MeasurableSpace (Download n) := fun _ ↦ MeasurableSpace.pi
    let instS : ∀ n, MeasurableSingletonClass (Download n) := fun _ ↦ inferInstance
    let extractDl : ∀ n : Fin hp.toRDCDSParams.N, PSCStorage hp F n → Download n := fun _ s j col ↦
      s.stor₁ ⟨j.1, j.2.trans_le hJ₁⟩ col
    let r : @ReadStep hp.toRDCDSParams F _ _ _ _ Ω _ P _ (PSCStorage hp F) _ _ _ st st Download
        instF instM instS :=
      { drop := D
        drop_card_le := hD
        dl := fun n ω ↦ extractDl n (st.stor n ω)
        measurable_dl := fun n ↦
          (@measurable_of_finite_singleton (PSCStorage hp F n) (Download n)
            (@Finite.of_fintype _ (instFintypePSCStorage hp F n))
            (instMeasurableSpacePSCStorage hp F n) (instMeasurableSingletonClassPSCStorage hp F n)
            (instM n) (extractDl n)).comp (st.measurable_stor n)
        det := fun n _ ↦ @condEntropyRVReal_comp_self Ω (Download n) (PSCStorage hp F n)
          _ (instF n) (instFintypePSCStorage hp F n) (instM n) (instS n)
          (instMeasurableSpacePSCStorage hp F n) (instMeasurableSingletonClassPSCStorage hp F n)
          (extractDl n) (st.stor n) P _
          (@measurable_of_finite_singleton (PSCStorage hp F n) (Download n)
            (@Finite.of_fintype _ (instFintypePSCStorage hp F n))
            (instMeasurableSpacePSCStorage hp F n) (instMeasurableSingletonClassPSCStorage hp F n)
            (instM n) (extractDl n))
          (st.measurable_stor n).aemeasurable
        correct := by
          let Avail := Finset.univ \ D
          have hcomp : st.msg = dec₁ ∘ (fun ω (n : Avail) ↦ extractDl n.1 (st.stor n.1 ω)) := by
            funext ω; exact (hdec₁ (W ω) (Z₁ ω) (Z₂ ω)).symm
          have hdl_meas : Measurable (fun ω (n : Avail) ↦ extractDl n.1 (st.stor n.1 ω)) :=
            (measurable_of_finite_singleton
              (fun st_sp : PSCStateSpace hp F ↦ fun (n : Avail) ↦
                extractDl n.1 (pscEncodeStor hp cn hB hL st_sp.1 st_sp.2.1 st_sp.2.2 n.1))).comp
              hmeas
          exact (congrArg (fun f ↦ condEntropyRVReal f _ P) hcomp).trans
            (condEntropyRVReal_comp_self (measurable_of_finite_singleton dec₁)
              hdl_meas.aemeasurable)
        stor_eq := fun _ ↦ rfl
        msg_eq := rfl }
    refine ⟨Download, instF, instM, instS,
      r, rfl, le_antisymm ?_ (downloadCost_ge_minDownloadLP_of_security r hsec)⟩
    rw [ReadStep.downloadCost_def, minDownloadLP_eq_case1_of_lt hp.hSKc hp.hSRr hCase]
    have hω := hp.omega_eq; have hSRr := hp.hSRr; have hKc := p.Kc_pos
    let den : ℕ := p.N - p.omega - D.card
    have hden_pos : 0 < den := by dsimp only [den, p] at *; omega
    have hden_real : (den : ℝ) = (p.N : ℝ) - D.card - p.R_r + p.S + 1 := by
      have h1 : p.omega ≤ p.N := by dsimp only [p]; have := hp.toRDCDSParams.omega_lt_N; omega
      have h2 : D.card ≤ p.N - p.omega := by omega
      have hω_real : (p.omega : ℝ) = (p.R_r : ℝ) - p.S - 1 := by
        rw [hω, Nat.cast_sub (by omega), Nat.cast_sub hSRr.le]; ring
      dsimp [den]; rw [Nat.cast_sub h2, Nat.cast_sub h1, hω_real]; ring
    have hden_ne : (den : ℝ) ≠ 0 := by exact_mod_cast hden_pos.ne'
    let k : ℕ := hp.canonicalL / den
    have hk_eq : ∑ j : Fin J₁, hp.γ ⟨j.1, j.2.trans_le hJ₁⟩ = k :=
      psc_read_case1_sum_γ hp D hCase hJ₁
    have hdvd : den ∣ hp.canonicalL := psc_read_case1_dvd hp D hCase hJ₁
    have hk_real : (k : ℝ) = (p.L : ℝ) / (den : ℝ) := by
      have hmul : den * k = hp.canonicalL := Nat.mul_div_cancel' hdvd
      have hmul_r : (den : ℝ) * (k : ℝ) = (p.L : ℝ) := by rw [hL]; exact_mod_cast hmul
      exact eq_div_of_mul_eq hden_ne (by linarith)
    have hsum_le : ∑ n ∈ Finset.univ \ D,
        shannonEntropyRVReal (r.dl n) P / Real.log (Fintype.card F) ≤
        ((p.N : ℝ) - D.card) * ((p.L : ℝ) / (den : ℝ)) := by
      calc ∑ n ∈ Finset.univ \ D,
            shannonEntropyRVReal (r.dl n) P / Real.log (Fintype.card F)
          ≤ ∑ _n ∈ Finset.univ \ D, (k : ℝ) := Finset.sum_le_sum fun n _ ↦ by
            have hcard : Fintype.card (Download n) = (Fintype.card F) ^ k := by
              rw [card_pi_fin_fun, hk_eq]
            exact qaryEntropyRV_le_nat_of_card_eq_pow (r.dl n) P hcard
        _ = ((Finset.univ \ D).card : ℝ) * (k : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((p.N : ℝ) - D.card) * ((p.L : ℝ) / (den : ℝ)) := by
            rw [hAvail_card, Nat.cast_sub hD_le_N, hk_real]
    calc (∑ n ∈ Finset.univ \ D,
            shannonEntropyRVReal (r.dl n) P / Real.log (Fintype.card F)) / (p.L : ℝ)
        ≤ (((p.N : ℝ) - D.card) * ((p.L : ℝ) / (den : ℝ))) / (p.L : ℝ) :=
            div_le_div_of_nonneg_right hsum_le hL_pos.le
      _ = ((p.N : ℝ) - D.card) / ((p.N : ℝ) - D.card - p.R_r + p.S + 1) := by
            rw [← hden_real]; field_simp
  · push Not at hCase
    obtain ⟨hJ₁, hJ₂, dec₂, hdec₂⟩ := psc_decode_case2_apply hp cn hB hL D hCase hD
    let D₁ := D.filter (fun n : Fin p.N ↦ p.S ≤ n.1)
    let J₁ := D.card + p.omega + p.K_c - p.N
    let J₂ := hp.α'₁ - (p.N - p.S - p.omega) + D₁.card + 1
    let Download : Fin hp.toRDCDSParams.N → Type u := PSCReadCase2Dl hp F J₁ J₂ hJ₂
    let instF := instFintypePSCReadCase2Dl hp F J₁ J₂ hJ₂
    let instM := instMeasurableSpacePSCReadCase2Dl hp F J₁ J₂ hJ₂
    let instS := instMeasurableSingletonClassPSCReadCase2Dl hp F J₁ J₂ hJ₂
    let extractDl : ∀ n : Fin hp.toRDCDSParams.N, PSCStorage hp F n → Download n := fun _ s ↦
      ⟨s.stor₁, fun hn i k col ↦ s.stor₂ hn ⟨i.1, i.2.trans_le hJ₁⟩ ⟨k.1, k.2.trans_le hJ₂⟩ col⟩
    let r : @ReadStep hp.toRDCDSParams F _ _ _ _ Ω _ P _ (PSCStorage hp F) _ _ _ st st Download
        instF instM instS :=
      { drop := D
        drop_card_le := hD
        dl := fun n ω ↦ extractDl n (st.stor n ω)
        measurable_dl := fun n ↦
          (@measurable_of_finite_singleton (PSCStorage hp F n) (Download n)
            (@Finite.of_fintype _ (instFintypePSCStorage hp F n))
            (instMeasurableSpacePSCStorage hp F n) (instMeasurableSingletonClassPSCStorage hp F n)
            (instM n) (extractDl n)).comp (st.measurable_stor n)
        det := fun n _ ↦ @condEntropyRVReal_comp_self Ω (Download n) (PSCStorage hp F n)
          _ (instF n) (instFintypePSCStorage hp F n) (instM n) (instS n)
          (instMeasurableSpacePSCStorage hp F n) (instMeasurableSingletonClassPSCStorage hp F n)
          (extractDl n) (st.stor n) P _
          (@measurable_of_finite_singleton (PSCStorage hp F n) (Download n)
            (@Finite.of_fintype _ (instFintypePSCStorage hp F n))
            (instMeasurableSpacePSCStorage hp F n) (instMeasurableSingletonClassPSCStorage hp F n)
            (instM n) (extractDl n))
          (st.measurable_stor n).aemeasurable
        correct := by
          let Avail := Finset.univ \ D
          have hcomp : st.msg = dec₂ ∘ (fun ω (n : Avail) ↦ extractDl n.1 (st.stor n.1 ω)) := by
            funext ω; exact (hdec₂ (W ω) (Z₁ ω) (Z₂ ω)).symm
          have hdl_meas : Measurable (fun ω (n : Avail) ↦ extractDl n.1 (st.stor n.1 ω)) :=
            (measurable_of_finite_singleton
              (fun st_sp : PSCStateSpace hp F ↦ fun (n : Avail) ↦
                extractDl n.1 (pscEncodeStor hp cn hB hL st_sp.1 st_sp.2.1 st_sp.2.2 n.1))).comp
              hmeas
          exact (congrArg (fun f ↦ condEntropyRVReal f _ P) hcomp).trans
            (condEntropyRVReal_comp_self (measurable_of_finite_singleton dec₂)
              hdl_meas.aemeasurable)
        stor_eq := fun _ ↦ rfl
        msg_eq := rfl }
    refine ⟨Download, instF, instM, instS,
      r, rfl, le_antisymm ?_ (downloadCost_ge_minDownloadLP_of_security r hsec)⟩
    rw [ReadStep.downloadCost_def, minDownloadLP_eq_case2_of_lt hp.hSKc hp.hSRr hCase hD]
    let D₂ := D.filter (fun n : Fin p.N ↦ n.1 < p.S)
    let A := (Finset.univ \ D).filter (fun n : Fin p.N ↦ p.S ≤ n.1)
    let B_set := (Finset.univ \ D).filter (fun n : Fin p.N ↦ n.1 < p.S)
    obtain ⟨hdisjAB, hunionAB, hA_card, hB_card, hD₁_le, hD₂_le, hD_add⟩ := avail_split_cards p D
    have hω := hp.omega_eq; have hSRr := hp.hSRr; have hRrN := hp.toRDCDSParams.hRr_le
    have hD₁_le_D : D₁.card ≤ D.card := Finset.card_filter_le _ _
    let den : ℕ := p.N - p.S - p.omega - D₁.card
    have hden_pos : 0 < den := by dsimp only [den, p] at *; omega
    have hden_real : (den : ℝ) = (p.N : ℝ) - D₁.card - p.R_r + 1 := by
      have h1 : p.S ≤ p.N := p.hS_le
      have h2 : p.omega ≤ p.N - p.S := by dsimp only [p] at *; omega
      have h3 : D₁.card ≤ p.N - p.S - p.omega := by dsimp only [p] at *; omega
      have hω_real : (p.omega : ℝ) = (p.R_r : ℝ) - p.S - 1 := by
        rw [hω, Nat.cast_sub (by omega), Nat.cast_sub hSRr.le]; ring
      dsimp [den]; rw [Nat.cast_sub h3, Nat.cast_sub h2, Nat.cast_sub h1, hω_real]; ring
    have hden_ne : (den : ℝ) ≠ 0 := by exact_mod_cast hden_pos.ne'
    let m : ℕ := hp.L' / den
    have hm_eq : ∑ k : Fin J₂, hp.γ' ⟨k.1, k.2.trans_le hJ₂⟩ = m :=
      psc_read_case2_sum_γ' hp D hJ₂
    have hdvd : den ∣ hp.L' := psc_read_case2_dvd hp D hD
    have hL'_real : (hp.L' : ℝ) = (p.L : ℝ) / (p.K_c : ℝ) := by
      have hmul : (p.K_c : ℝ) * (hp.L' : ℝ) = (p.L : ℝ) := by
        rw [hL, ← hp.Kc_mul_L']; push_cast; rfl
      exact eq_div_of_mul_eq hKc_pos.ne' (by linarith)
    have hm_real : (m : ℝ) = (p.L : ℝ) / ((p.K_c : ℝ) * (den : ℝ)) := by
      have hmul : den * m = hp.L' := Nat.mul_div_cancel' hdvd
      have hmul_r : (den : ℝ) * (m : ℝ) = (hp.L' : ℝ) := by exact_mod_cast hmul
      rw [eq_div_of_mul_eq hden_ne (by linarith : (m : ℝ) * (den : ℝ) = (hp.L' : ℝ)), hL'_real]
      ring
    have hsumB : ∑ n ∈ B_set,
        shannonEntropyRVReal (r.dl n) P / Real.log (Fintype.card F) ≤
        ((p.S : ℝ) - D₂.card) * ((p.L : ℝ) / (p.K_c : ℝ)) := by
      calc ∑ n ∈ B_set,
            shannonEntropyRVReal (r.dl n) P / Real.log (Fintype.card F)
          ≤ ∑ _n ∈ B_set, (hp.L' : ℝ) := Finset.sum_le_sum fun n hn ↦ by
            have hnS : n.1 < p.S := (Finset.mem_filter.1 hn).2
            have heq : Download n ≃ PSCPrimaryVec hp F :=
              { toFun := PSCReadCase2Dl.dl₁
                invFun := fun v ↦ ⟨v, fun h ↦ absurd hnS h⟩
                left_inv := fun d ↦ by ext <;> [rfl; exact absurd hnS ‹_›]
                right_inv := fun _ ↦ rfl }
            have hcard : Fintype.card (Download n) = (Fintype.card F) ^ hp.L' := by
              rw [Fintype.card_congr heq, card_PSCPrimaryVec]
            exact qaryEntropyRV_le_nat_of_card_eq_pow (r.dl n) P hcard
        _ = (B_set.card : ℝ) * (hp.L' : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((p.S : ℝ) - D₂.card) * ((p.L : ℝ) / (p.K_c : ℝ)) := by
            rw [hB_card, Nat.cast_sub hD₂_le, hL'_real]
    have hsumA : ∑ n ∈ A,
        shannonEntropyRVReal (r.dl n) P / Real.log (Fintype.card F) ≤
        ((p.N : ℝ) - p.S - D₁.card) * ((hp.L' : ℝ) + (J₁ : ℝ) * (m : ℝ)) := by
      calc ∑ n ∈ A,
            shannonEntropyRVReal (r.dl n) P / Real.log (Fintype.card F)
          ≤ ∑ _n ∈ A, ((hp.L' : ℝ) + (J₁ : ℝ) * (m : ℝ)) := Finset.sum_le_sum fun n hn ↦ by
            have hnS : ¬ n.1 < p.S := not_lt.2 (Finset.mem_filter.1 hn).2
            have heq : Download n ≃ PSCPrimaryVec hp F ×
                (Fin J₁ → ∀ k : Fin J₂, Fin (hp.γ' ⟨k.1, k.2.trans_le hJ₂⟩) → F) :=
              { toFun := fun d ↦ (d.dl₁, d.dl₂ hnS)
                invFun := fun p_dl ↦ ⟨p_dl.1, fun _ ↦ p_dl.2⟩
                left_inv := fun d ↦ by ext <;> rfl
                right_inv := fun _ ↦ rfl }
            have hcard : Fintype.card (Download n) = (Fintype.card F) ^ (hp.L' + J₁ * m) := by
              rw [Fintype.card_congr heq, Fintype.card_prod, card_PSCPrimaryVec,
                Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                card_pi_fin_fun, hm_eq, ← pow_mul, ← pow_add, mul_comm]
            have hle := qaryEntropyRV_le_nat_of_card_eq_pow (r.dl n) P hcard
            push_cast at hle; exact hle
        _ = (A.card : ℝ) * ((hp.L' : ℝ) + (J₁ : ℝ) * (m : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((p.N : ℝ) - p.S - D₁.card) * ((hp.L' : ℝ) + (J₁ : ℝ) * (m : ℝ)) := by
            rw [hA_card, Nat.cast_sub hD₁_le, Nat.cast_sub p.hS_le]
    have hJ₁_real : (J₁ : ℝ) = (D.card : ℝ) + p.omega + p.K_c - p.N := by
      dsimp [J₁]; rw [Nat.cast_sub hCase.le]; push_cast; rfl
    have hD_real : (D.card : ℝ) = (D₁.card : ℝ) + D₂.card := by exact_mod_cast hD_add.symm
    have hω_real : (p.omega : ℝ) = (p.R_r : ℝ) - p.S - 1 := by
      rw [hω, Nat.cast_sub (by omega), Nat.cast_sub hSRr.le]; ring
    have htot : ∑ n ∈ Finset.univ \ D,
        shannonEntropyRVReal (r.dl n) P / Real.log (Fintype.card F) ≤
        ((p.N : ℝ) - p.S - D₁.card) * ((hp.L' : ℝ) + (J₁ : ℝ) * (m : ℝ)) +
          ((p.S : ℝ) - D₂.card) * ((p.L : ℝ) / (p.K_c : ℝ)) := by
      rw [← hunionAB, Finset.sum_union hdisjAB]; linarith
    calc (∑ n ∈ Finset.univ \ D,
            shannonEntropyRVReal (r.dl n) P / Real.log (Fintype.card F)) / (p.L : ℝ)
        ≤ (((p.N : ℝ) - p.S - D₁.card) * ((hp.L' : ℝ) + (J₁ : ℝ) * (m : ℝ)) +
            ((p.S : ℝ) - D₂.card) * ((p.L : ℝ) / (p.K_c : ℝ))) / (p.L : ℝ) :=
            div_le_div_of_nonneg_right htot hL_pos.le
      _ = ((p.N : ℝ) - p.S - D₁.card) / ((p.N : ℝ) - D₁.card - p.R_r + 1) -
            ((p.S : ℝ) - D₂.card) * ((p.R_r : ℝ) - p.S - 1) /
              ((p.K_c : ℝ) * ((p.N : ℝ) - D₁.card - p.R_r + 1)) := by
            rw [hL'_real, hm_real, hJ₁_real, hD_real, hω_real, ← hden_real]
            have hL_ne : (p.L : ℝ) ≠ 0 := hL_pos.ne'
            have hKc_ne : (p.K_c : ℝ) ≠ 0 := hKc_pos.ne'
            field_simp; rw [hden_real]; ring

/-- Operational request specification at a single time slot: either a read with dropout set `drop`
(`drop.card ≤ p.N - p.R_r`) or an update with dropout set `drop` and security level `X`
(`drop.card + X ≤ p.omega`, corresponding to at least `p.N - p.omega + X` available servers). -/
inductive OpSpec (p : RDCDSParams) : Type where
  /-- Read operation request with dropout set `drop`. -/
  | read (drop : Finset (Fin p.N)) (hdrop : drop.card ≤ p.N - p.R_r) : OpSpec p
  /-- Update operation request with dropout set `drop` and security level `X`. -/
  | update (drop : Finset (Fin p.N)) (X : ℕ) (hDX : drop.card + X ≤ p.omega) : OpSpec p

/-- Predicate asserting that an `OperationStep` executes the requested `OpSpec` at optimal
communication cost (`r.downloadCost = minDownloadLP p D` for reads,
`u.uploadCost = minUploadLP p D X` for updates). -/
def OpSpec.matchesOptimal {p : RDCDSParams} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {Ω : Type v} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Storage : Fin p.N → Type s}
    [∀ n, Fintype (Storage n)] [∀ n, MeasurableSpace (Storage n)]
    [∀ n, MeasurableSingletonClass (Storage n)] {st₀ st₁ : StorageState p F Ω P Storage}
    (op : OpSpec p) (step : OperationStep.{u, v, s, w} st₀ st₁) : Prop :=
  match op with
  | .read D _ => OperationStep.casesOn (motive := fun _ ↦ Prop) step
      (fun r ↦ r.drop = D ∧ r.downloadCost = minDownloadLP p D) (fun _ ↦ False)
  | .update D X _ => OperationStep.casesOn (motive := fun _ ↦ Prop) step
      (fun _ ↦ False) (fun u ↦ u.drop = D ∧ u.X = X ∧ u.uploadCost = minUploadLP p D X)

/-- Evaluation of `OpSpec.matchesOptimal` on a matching read step. -/
@[simp]
lemma OpSpec.matchesOptimal_read {p : RDCDSParams} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {Ω : Type v} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Storage : Fin p.N → Type s}
    [∀ n, Fintype (Storage n)] [∀ n, MeasurableSpace (Storage n)]
    [∀ n, MeasurableSingletonClass (Storage n)] {st₀ st₁ : StorageState p F Ω P Storage}
    {Download : Fin p.N → Type w} [∀ n, Fintype (Download n)]
    [∀ n, MeasurableSpace (Download n)] [∀ n, MeasurableSingletonClass (Download n)]
    (D : Finset (Fin p.N)) (hD : D.card ≤ p.N - p.R_r) (r : ReadStep st₀ st₁ Download) :
    (OpSpec.read D hD).matchesOptimal (OperationStep.read r) ↔
      r.drop = D ∧ r.downloadCost = minDownloadLP p D := Iff.rfl

/-- Evaluation of `OpSpec.matchesOptimal` on a matching update step. -/
@[simp]
lemma OpSpec.matchesOptimal_update {p : RDCDSParams} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {Ω : Type v} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Storage : Fin p.N → Type s}
    [∀ n, Fintype (Storage n)] [∀ n, MeasurableSpace (Storage n)]
    [∀ n, MeasurableSingletonClass (Storage n)] {st₀ st₁ : StorageState p F Ω P Storage}
    {Upload : Fin p.N → Type w} [∀ n, Fintype (Upload n)]
    [∀ n, MeasurableSpace (Upload n)] [∀ n, MeasurableSingletonClass (Upload n)]
    (D : Finset (Fin p.N)) (X : ℕ) (hDX : D.card + X ≤ p.omega)
    (u : UpdateStep st₀ st₁ Upload) :
    (OpSpec.update D X hDX).matchesOptimal (OperationStep.update u) ↔
      u.drop = D ∧ u.X = X ∧ u.uploadCost = minUploadLP p D X := Iff.rfl

end PSCOperational

end Papers.arxiv_2511_08278

end
