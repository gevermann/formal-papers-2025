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

public import Papers.arxiv_2511_08278.PSCRead

/-!
# Homogeneous Cauchy-Staircase Operational Achievability for RDCDS

Operational probability-space and infinite-horizon trajectory achievability for the homogeneous
Cauchy-staircase coding scheme (`HomParams`, $K_c \le S$, $K_c \le R_r$) under standard Lean
axioms, proving $R_r$-recoverability, the uniform $L / K_c$ per-server storage bound across all
$N$ servers, $\Omega$-security, exact achievability of the download and upload linear-programming
bounds `minDownloadLP` and `minUploadLP`, the tight update threshold $R_u = N - \Omega + X$, and
infinite-horizon trajectory achievability (`arXiv:2511.08278v1`,
`rdcds.tex`).

## Main declarations

- **Homogeneous storage and noise carriers**: `HomStorage`, `HomNoiseRaw`, `HomStateSpace`,
  `toHomFullNoise`, `ofHomFullNoise`, `hom_sum_γ_eq_div_Kc`, `hom_Kc_dvd_canonicalL`,
  `card_HomStorage`, `homEncodeStor`, `homStorageState`, `homStorageState_all_storageBound`,
  `homStorageState_omega_secure`.
- **Homogeneous read and update achievability**: `homReadStep_exists`, `HomUpdateRand`,
  `homStepNoise`, `homState_add_uniform`, `homUpdateStep_exists`.
- **Update threshold and infinite-horizon trajectory achievability**: `hom_hasUpdateThreshold`,
  `hom_trajectory_achievability`.

## Source correspondence

In `rdcds.tex` (`arXiv:2511.08278v1`):
- Section III (`Remark \ref{remark:homogeneous}`): `HomStorage`, `homStorageState`,
  `homStorageState_all_storageBound`, `homStorageState_omega_secure`, `homReadStep_exists`,
  `homUpdateStep_exists`, `hom_hasUpdateThreshold`, and `hom_trajectory_achievability`.

## Formalization Notes

None in this operational module; all algebraic staircase parameterizations imported from
`Papers/arxiv_2511_08278/StaircaseSchemes.lean` and `Papers/arxiv_2511_08278/AlgebraicUpdate.lean`
are documented in `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2511_08278

universe u v

/-! ### 1. Homogeneous Storage Carrier, State Construction, and Security -/

section HomStorageAndState

/-- Server storage alphabet `HomStorage hp F n` for the homogeneous scheme: stores one
Cauchy-staircase vector across all `hp.G₁` blocks at every server. -/
@[ext]
structure HomStorage (hp : HomParams) (F : Type u) (_ : Fin hp.toRDCDSParams.N) : Type u where
  /-- Staircase storage vector across all `hp.G₁` blocks. -/
  vec : ∀ j : Fin hp.G₁, Fin (hp.γ j) → F

/-- `Fintype` instance for `HomStorage`, induced from the product over staircase blocks. -/
instance instFintypeHomStorage (hp : HomParams) (F : Type u) [Fintype F]
    (n : Fin hp.toRDCDSParams.N) : Fintype (HomStorage hp F n) :=
  Fintype.ofEquiv (∀ j : Fin hp.G₁, Fin (hp.γ j) → F)
    ⟨HomStorage.mk, HomStorage.vec, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `Nonempty` instance for `HomStorage` when the base alphabet `F` is nonempty. -/
instance instNonemptyHomStorage (hp : HomParams) (F : Type u) [Nonempty F]
    (n : Fin hp.toRDCDSParams.N) : Nonempty (HomStorage hp F n) :=
  ⟨⟨Classical.arbitrary _⟩⟩

/-- Discrete (`⊤`) measurable space on `HomStorage`. -/
instance instMeasurableSpaceHomStorage (hp : HomParams) (F : Type u)
    (n : Fin hp.toRDCDSParams.N) : MeasurableSpace (HomStorage hp F n) := ⊤

/-- Singletons are measurable under the discrete measurable space on `HomStorage`. -/
instance instMeasurableSingletonClassHomStorage (hp : HomParams) (F : Type u)
    (n : Fin hp.toRDCDSParams.N) : MeasurableSingletonClass (HomStorage hp F n) := ⟨fun _ ↦ trivial⟩

/-- Measurable raw noise tuple type for `HomParams`. -/
abbrev HomNoiseRaw (hp : HomParams) (F : Type u) :=
  ∀ j : Fin hp.G₁, Fin hp.toRDCDSParams.omega → Fin (hp.γ j) → F

/-- State-randomness space `(W, Z)` for `HomParams`. -/
abbrev HomStateSpace (hp : HomParams) (F : Type u) :=
  (Fin hp.toRDCDSParams.L → F) × HomNoiseRaw hp F

/-- Converts raw noise `HomNoiseRaw` into the matrix family `ScFullNoise hp.specHom F`. -/
def toHomFullNoise (hp : HomParams) {F : Type u} (Z : HomNoiseRaw hp F) :
    ScFullNoise hp.specHom F :=
  fun j ↦ Matrix.of fun r c ↦
    Z j (Fin.cast (by rw [hp.specHom_β j, Nat.add_sub_cancel_left]) r) c

/-- Extracts raw noise `HomNoiseRaw` from the matrix family `ScFullNoise hp.specHom F`. -/
def ofHomFullNoise (hp : HomParams) {F : Type u} (Z : ScFullNoise hp.specHom F) :
    HomNoiseRaw hp F :=
  fun j r c ↦
    Z j (Fin.cast (show hp.toRDCDSParams.omega = hp.specHom.β j - hp.specHom.α j by
      rw [hp.specHom_β j, Nat.add_sub_cancel_left]) r) c

/-- Round-trip identity `toHomFullNoise (ofHomFullNoise Z) = Z`. -/
@[simp]
lemma toHomFullNoise_ofHomFullNoise (hp : HomParams) {F : Type u}
    (Z : ScFullNoise hp.specHom F) : toHomFullNoise hp (ofHomFullNoise hp Z) = Z := by
  ext j r c; rfl

/-- Round-trip identity `ofHomFullNoise (toHomFullNoise Z) = Z`. -/
@[simp]
lemma ofHomFullNoise_toHomFullNoise (hp : HomParams) {F : Type u}
    (Z : HomNoiseRaw hp F) : ofHomFullNoise hp (toHomFullNoise hp Z) = Z := by
  ext j r c; rfl

/-- Additivity of `toHomFullNoise`. -/
lemma toHomFullNoise_add (hp : HomParams) {F : Type u} [Add F]
    (Z₁ Z₂ : HomNoiseRaw hp F) :
    toHomFullNoise hp (Z₁ + Z₂) = toHomFullNoise hp Z₁ + toHomFullNoise hp Z₂ := rfl

private lemma toHomFullNoise_bijective (hp : HomParams) {F : Type u} :
    Function.Bijective (toHomFullNoise hp (F := F)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨ofHomFullNoise hp, ofHomFullNoise_toHomFullNoise hp, toHomFullNoise_ofHomFullNoise hp⟩

private lemma hom_last_block_α (hp : HomParams) :
    hp.α ⟨hp.G₁ - 1, by have := hp.G₁_pos; omega⟩ = hp.toRDCDSParams.K_c := by
  have hKc := hp.Kc_le_α₁; have hG := hp.G₁_def
  rw [hp.α_def]; dsimp only; omega

/-- The total homogeneous staircase column count equals `hp.canonicalL / hp.toRDCDSParams.K_c`. -/
theorem hom_sum_γ_eq_div_Kc (hp : HomParams) :
    ∑ j : Fin hp.G₁, hp.γ j = hp.canonicalL / hp.toRDCDSParams.K_c := by
  let last : Fin hp.G₁ := ⟨hp.G₁ - 1, by have := hp.G₁_pos; omega⟩
  have hsum : ∑ j : Fin hp.G₁, hp.γ j = ∑ r : Fin (last.1 + 1), hp.γ ⟨r.1, by omega⟩ :=
    Fintype.sum_equiv (finCongr (by dsimp [last]; have := hp.G₁_pos; omega)) _ _ (fun _ ↦ rfl)
  rw [hsum, hp.sum_γ_eq_lam last, hp.lam_def, hom_last_block_α hp]

/-- Divisibility `K_c ∣ canonicalL` for `HomParams`. -/
theorem hom_Kc_dvd_canonicalL (hp : HomParams) :
    hp.toRDCDSParams.K_c ∣ hp.canonicalL := by
  rw [← hom_last_block_α hp]; exact hp.α_dvd_canonicalL _

/-- Cardinality of `HomStorage hp F n` equals `|F| ^ (canonicalL / K_c)`. -/
lemma card_HomStorage (hp : HomParams) (F : Type u) [Fintype F]
    (n : Fin hp.toRDCDSParams.N) :
    Fintype.card (HomStorage hp F n) =
      (Fintype.card F) ^ (hp.canonicalL / hp.toRDCDSParams.K_c) := by
  have heq : HomStorage hp F n ≃ (∀ j : Fin hp.G₁, Fin (hp.γ j) → F) :=
    ⟨HomStorage.vec, HomStorage.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr heq, card_pi_fin_fun, hom_sum_γ_eq_div_Kc]

/-- Encodes `(W, Z)` into server `n`'s storage alphabet `HomStorage hp F n`. -/
def homEncodeStor (hp : HomParams) {B : ℕ} {F : Type u} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.specHom.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    (W : Fin hp.toRDCDSParams.L → F) (Z : HomNoiseRaw hp F)
    (n : Fin hp.toRDCDSParams.N) : HomStorage hp F n :=
  ⟨homStor hp cn hB (W ∘ Fin.cast hL.symm) (toHomFullNoise hp Z) n⟩

private lemma homStor_submatrix_apply (hp : HomParams) {B m : ℕ} {F : Type*} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.specHom.R_rows ≤ B)
    (W : Fin hp.canonicalL → F) (Z : ScFullNoise hp.specHom F)
    (r : Fin m → Fin hp.toRDCDSParams.N) (i : Fin m) (j : Fin hp.G₁) (col : Fin (hp.γ j)) :
    homStor hp cn hB W Z (r i) j col =
      ((homC hp cn hB).submatrix r id * scGen hp.specHom W Z j) i col := by
  rw [homStor_def]
  let j' : Fin hp.specHom.G := j
  let W' : Fin hp.specHom.L_msg → F := W
  let col' : Fin (hp.specHom.γ j') := col
  change (homC hp cn hB * scGen hp.specHom W' Z j') (r i) col' =
    ((homC hp cn hB).submatrix r id * scGen hp.specHom W' Z j') i col'
  rw [Matrix.mul_apply, Matrix.mul_apply]; rfl

private lemma hom_recover_apply (hp : HomParams) {B : ℕ} {F : Type u} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.specHom.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    (ℛ : Finset (Fin hp.toRDCDSParams.N)) (hℛ : hp.toRDCDSParams.R_r ≤ ℛ.card) :
    ∃ dec : (∀ _ : ℛ, HomStorage hp F _) → (Fin hp.toRDCDSParams.L → F),
      ∀ (W : Fin hp.toRDCDSParams.L → F) (Z : HomNoiseRaw hp F),
        dec (fun n ↦ homEncodeStor hp cn hB hL W Z n.1) = W := by
  obtain ⟨dec₀, hdec₀⟩ := hom_recover_of_card_ge hp cn hB ℛ hℛ
  refine ⟨fun s ↦ (dec₀ (fun n ↦ (s n).vec)) ∘ Fin.cast hL, fun W Z ↦ ?_⟩
  ext idx
  change dec₀ (fun n ↦ homStor hp cn hB (W ∘ Fin.cast hL.symm) (toHomFullNoise hp Z) n.1)
    (Fin.cast hL idx) = W idx
  rw [hdec₀]; simp

private lemma homEncodeStor_entropy_le (hp : HomParams) {B : ℕ} {F : Type u} [Field F] [Fintype F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.specHom.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → (Fin hp.toRDCDSParams.L → F)) (Z : Ω → HomNoiseRaw hp F)
    (n : Fin hp.toRDCDSParams.N) :
    shannonEntropyRVReal (fun ω ↦ homEncodeStor hp cn hB hL (W ω) (Z ω) n) P /
        Real.log (Fintype.card F) ≤
      (hp.toRDCDSParams.L : ℝ) / hp.toRDCDSParams.K_c := by
  have hle := qaryEntropyRV_le_nat_of_card_eq_pow
    (fun ω ↦ homEncodeStor hp cn hB hL (W ω) (Z ω) n) P (card_HomStorage hp F n)
  rw [qaryEntropyRV_def] at hle
  refine hle.trans (le_of_eq ?_)
  have hKc_pos : (0 : ℝ) < hp.toRDCDSParams.K_c := by exact_mod_cast hp.toRDCDSParams.Kc_pos
  have hmul : hp.toRDCDSParams.K_c * (hp.canonicalL / hp.toRDCDSParams.K_c) = hp.canonicalL :=
    Nat.mul_div_cancel' (hom_Kc_dvd_canonicalL hp)
  have hmul_r : (hp.toRDCDSParams.K_c : ℝ) * ((hp.canonicalL / hp.toRDCDSParams.K_c : ℕ) : ℝ) =
      (hp.toRDCDSParams.L : ℝ) := by rw [hL]; exact_mod_cast hmul
  rw [← hmul_r, mul_div_cancel_left₀ _ hKc_pos.ne']

/-- Constructs a valid `StorageState` from any uniformly distributed `(W, Z)` on
`HomStateSpace hp F`. -/
def homStorageState (hp : HomParams) {B : ℕ} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.specHom.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → (Fin hp.toRDCDSParams.L → F)) (Z : Ω → HomNoiseRaw hp F)
    (hmeas : Measurable (fun ω ↦ (W ω, Z ω)))
    (hunif : P.map (fun ω ↦ (W ω, Z ω)) =
      (PMF.uniformFintype (HomStateSpace hp F)).toMeasure) :
    StorageState hp.toRDCDSParams F Ω P (HomStorage hp F) where
  msg := W
  stor n ω := homEncodeStor hp cn hB hL (W ω) (Z ω) n
  measurable_msg := measurable_fst.comp hmeas
  measurable_stor n := (measurable_of_finite_singleton
    (fun st : HomStateSpace hp F ↦ homEncodeStor hp cn hB hL st.1 st.2 n)).comp hmeas
  unif_msg := (indepFun_of_map_prod_eq_uniformFintype
    (measurable_fst.comp hmeas).aemeasurable
    (measurable_snd.comp hmeas).aemeasurable hunif).1
  recover ℛ hℛ := by
    obtain ⟨dec, hdec⟩ := hom_recover_apply hp cn hB hL ℛ (by omega)
    have hcomp : W = dec ∘ (fun ω (n : ℛ) ↦ homEncodeStor hp cn hB hL (W ω) (Z ω) n.1) := by
      funext ω; exact (hdec (W ω) (Z ω)).symm
    have hstor_meas : Measurable (fun ω (n : ℛ) ↦
        homEncodeStor hp cn hB hL (W ω) (Z ω) n.1) :=
      (measurable_of_finite_singleton
        (fun st : HomStateSpace hp F ↦ fun n : ℛ ↦
          homEncodeStor hp cn hB hL st.1 st.2 n.1)).comp hmeas
    exact (congrArg (fun f ↦ condEntropyRVReal f _ P) hcomp).trans
      (condEntropyRVReal_comp_self (measurable_of_finite_singleton dec) hstor_meas.aemeasurable)
  storageBound n _ := by exact homEncodeStor_entropy_le hp cn hB hL P W Z n

/-- Uniform per-server storage bound: every server `n` (constrained or unconstrained) in
`homStorageState` stores at most `L / K_c` `q`-ary units. -/
theorem homStorageState_all_storageBound (hp : HomParams) {B : ℕ} {F : Type u} [Field F]
    [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.specHom.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → (Fin hp.toRDCDSParams.L → F)) (Z : Ω → HomNoiseRaw hp F)
    (hmeas : Measurable (fun ω ↦ (W ω, Z ω)))
    (hunif : P.map (fun ω ↦ (W ω, Z ω)) =
      (PMF.uniformFintype (HomStateSpace hp F)).toMeasure)
    (n : Fin hp.toRDCDSParams.N) :
    shannonEntropyRVReal ((homStorageState hp cn hB hL P W Z hmeas hunif).stor n) P /
        Real.log (Fintype.card F) ≤
      (hp.toRDCDSParams.L : ℝ) / hp.toRDCDSParams.K_c :=
  homEncodeStor_entropy_le hp cn hB hL P W Z n

/-- Every `homStorageState` satisfies `p.omega`-security (`I(stor(𝒳); msg) = 0` for every server
subset `𝒳` of cardinality `p.omega`). -/
theorem homStorageState_omega_secure (hp : HomParams) {B : ℕ} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.specHom.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → (Fin hp.toRDCDSParams.L → F)) (Z : Ω → HomNoiseRaw hp F)
    (hmeas : Measurable (fun ω ↦ (W ω, Z ω)))
    (hunif : P.map (fun ω ↦ (W ω, Z ω)) =
      (PMF.uniformFintype (HomStateSpace hp F)).toMeasure)
    (𝒳 : Finset (Fin hp.toRDCDSParams.N)) (h𝒳 : 𝒳.card = hp.toRDCDSParams.omega) :
    mutualInfoRV
      (fun ω (n : 𝒳) ↦ (homStorageState hp cn hB hL P W Z hmeas hunif).stor n.1 ω)
      (homStorageState hp cn hB hL P W Z hmeas hunif).msg P = 0 := by
  let Obs := ∀ j : Fin hp.G₁, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ j)) F
  let φ : (Fin hp.toRDCDSParams.L → F) → HomNoiseRaw hp F → Obs := fun W₀ Z₀ j ↦
    (homC hp cn hB).submatrix (𝒳.orderEmbOfFin h𝒳) id *
      scGen hp.specHom (W₀ ∘ Fin.cast hL.symm) (toHomFullNoise hp Z₀) j
  have hφ_bij : ∀ W₀, Function.Bijective (φ W₀) := fun W₀ ↦
    (scGen_noise_bijective_of_card_omega hp.specHom hp.toRDCDSParams.omega hp.specHom_β
      (homC hp cn hB)
      (fun hr hc ↦ by rw [homC_def]; exact isUnit_cauchyC_castLE_submatrix cn hB hr hc)
      𝒳 h𝒳 (W₀ ∘ Fin.cast hL.symm)).comp (toHomFullNoise_bijective hp)
  have hW_meas : Measurable W := measurable_fst.comp hmeas
  have hZ_meas : Measurable Z := measurable_snd.comp hmeas
  have hW_unif : P.map W = (PMF.uniformFintype (Fin hp.toRDCDSParams.L → F)).toMeasure :=
    (indepFun_of_map_prod_eq_uniformFintype hW_meas.aemeasurable hZ_meas.aemeasurable hunif).1
  have hmap_WZ : P.map (fun ω ↦ (W ω, Z ω)) =
      (P.map W).prod (PMF.uniformFintype (HomNoiseRaw hp F)).toMeasure := by
    rw [hW_unif, hunif, uniformFintype_toMeasure_prod]
  let _ : MeasurableSpace Obs := ⊤
  let _ : MeasurableSingletonClass Obs := ⟨fun _ ↦ trivial⟩
  obtain ⟨_, _, hIW⟩ := indepFun_of_bij_uniform hW_meas.aemeasurable hZ_meas.aemeasurable
    hmap_WZ hφ_bij (measurable_of_finite_singleton (fun p : HomStateSpace hp F ↦ φ p.1 p.2))
  let extract : Obs → (∀ n : 𝒳, HomStorage hp F n.1) := fun obs n ↦
    ⟨fun j col ↦ obs j ((𝒳.orderIsoOfFin h𝒳).symm n) col⟩
  have hextract_eq : (fun ω (n : 𝒳) ↦
        (homStorageState hp cn hB hL P W Z hmeas hunif).stor n.1 ω) =
      fun ω ↦ extract (φ (W ω) (Z ω)) := by
    funext ω n
    have hidx : 𝒳.orderEmbOfFin h𝒳 ((𝒳.orderIsoOfFin h𝒳).symm n) = n.1 :=
      congrArg Subtype.val ((𝒳.orderIsoOfFin h𝒳).apply_symm_apply n)
    refine HomStorage.ext ?_; funext j col
    change homStor hp cn hB (W ω ∘ Fin.cast hL.symm) (toHomFullNoise hp (Z ω)) n.1 j col = _
    conv_lhs => rw [← hidx]
    exact homStor_submatrix_apply hp cn hB _ _ (𝒳.orderEmbOfFin h𝒳) ((𝒳.orderIsoOfFin h𝒳).symm n)
      j col
  change mutualInfoRV (fun ω (n : 𝒳) ↦
      (homStorageState hp cn hB hL P W Z hmeas hunif).stor n.1 ω) W P = 0
  rw [hextract_eq]
  have hφ_meas : Measurable (fun ω ↦ φ (W ω) (Z ω)) :=
    (measurable_of_finite_singleton (fun p : HomStateSpace hp F ↦ φ p.1 p.2)).comp hmeas
  have hstor_meas : Measurable (fun ω ↦ extract (φ (W ω) (Z ω))) :=
    (measurable_of_finite_singleton extract).comp hφ_meas
  rw [mutualInfoRV_comm hstor_meas.aemeasurable hW_meas.aemeasurable]
  exact mutualInfoRV_comp_right_eq_zero hW_meas.aemeasurable hφ_meas.aemeasurable
    (measurable_of_finite_singleton extract) hIW

end HomStorageAndState

/-! ### 2. Homogeneous Read Operation Achievability -/

section HomRead

private lemma hom_commCost_le_div {p : RDCDSParams} {F : Type u} [Field F] [Fintype F]
    {Ω : Type v} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Finset (Fin p.N))
    {Msg : Fin p.N → Type u} [∀ n, Fintype (Msg n)] [∀ n, MeasurableSpace (Msg n)]
    [∀ n, MeasurableSingletonClass (Msg n)] (f : ∀ n, Ω → Msg n)
    {den : ℕ} (hden_pos : 0 < den) (hdvd : den ∣ p.L)
    (hcard : ∀ n ∈ Finset.univ \ D, Fintype.card (Msg n) = (Fintype.card F) ^ (p.L / den)) :
    (∑ n ∈ Finset.univ \ D, shannonEntropyRVReal (f n) P / Real.log (Fintype.card F)) /
        (p.L : ℝ) ≤
      ((p.N : ℝ) - D.card) / (den : ℝ) := by
  have hL_pos : (0 : ℝ) < p.L := by exact_mod_cast p.L_pos
  have hden_ne : (den : ℝ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  have hD_le_N : D.card ≤ p.N := by simpa using Finset.card_le_univ D
  have hAvail_card : (Finset.univ \ D).card = p.N - D.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]
  have hk_real : ((p.L / den : ℕ) : ℝ) = (p.L : ℝ) / (den : ℝ) := by
    have hmul : (den : ℝ) * ((p.L / den : ℕ) : ℝ) = (p.L : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    exact eq_div_of_mul_eq hden_ne (by linarith)
  have hsum_le : ∑ n ∈ Finset.univ \ D,
      shannonEntropyRVReal (f n) P / Real.log (Fintype.card F) ≤
      ((p.N : ℝ) - D.card) * ((p.L : ℝ) / (den : ℝ)) := by
    calc ∑ n ∈ Finset.univ \ D, shannonEntropyRVReal (f n) P / Real.log (Fintype.card F)
        ≤ ∑ _n ∈ Finset.univ \ D, ((p.L / den : ℕ) : ℝ) := Finset.sum_le_sum fun n hn ↦
          qaryEntropyRV_le_nat_of_card_eq_pow (f n) P (hcard n hn)
      _ = ((Finset.univ \ D).card : ℝ) * ((p.L / den : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((p.N : ℝ) - D.card) * ((p.L : ℝ) / (den : ℝ)) := by
          rw [hAvail_card, Nat.cast_sub hD_le_N, hk_real]
  calc (∑ n ∈ Finset.univ \ D, shannonEntropyRVReal (f n) P / Real.log (Fintype.card F)) /
          (p.L : ℝ)
      ≤ (((p.N : ℝ) - D.card) * ((p.L : ℝ) / (den : ℝ))) / (p.L : ℝ) :=
          div_le_div_of_nonneg_right hsum_le hL_pos.le
    _ = ((p.N : ℝ) - D.card) / (den : ℝ) := by field_simp

private lemma hom_read_last_α (hp : HomParams) (D : Finset (Fin hp.toRDCDSParams.N))
    (hJ : hp.α₁ - (hp.toRDCDSParams.N - hp.toRDCDSParams.omega) + D.card + 1 ≤ hp.G₁) :
    let J := hp.α₁ - (hp.toRDCDSParams.N - hp.toRDCDSParams.omega) + D.card + 1
    hp.α ⟨J - 1, by omega⟩ = hp.toRDCDSParams.N - hp.toRDCDSParams.omega - D.card := by
  intro J; have h1 := hp.N_sub_omega_le_α₁
  rw [hp.α_def]; dsimp only [J]; omega

private lemma hom_read_sum_γ (hp : HomParams) (D : Finset (Fin hp.toRDCDSParams.N))
    (hJ : hp.α₁ - (hp.toRDCDSParams.N - hp.toRDCDSParams.omega) + D.card + 1 ≤ hp.G₁) :
    ∑ j : Fin (hp.α₁ - (hp.toRDCDSParams.N - hp.toRDCDSParams.omega) + D.card + 1),
      hp.γ ⟨j.1, j.2.trans_le hJ⟩ =
      hp.canonicalL / (hp.toRDCDSParams.N - hp.toRDCDSParams.omega - D.card) := by
  let J := hp.α₁ - (hp.toRDCDSParams.N - hp.toRDCDSParams.omega) + D.card + 1
  let last : Fin hp.G₁ := ⟨J - 1, by omega⟩
  have hsum : ∑ j : Fin J, hp.γ ⟨j.1, j.2.trans_le hJ⟩ =
      ∑ r : Fin (last.1 + 1), hp.γ ⟨r.1, by omega⟩ :=
    Fintype.sum_equiv (finCongr rfl) _ _ (fun _ ↦ rfl)
  rw [hsum, hp.sum_γ_eq_lam last, hp.lam_def, hom_read_last_α hp D hJ]

private lemma hom_read_dvd (hp : HomParams) (D : Finset (Fin hp.toRDCDSParams.N))
    (hJ : hp.α₁ - (hp.toRDCDSParams.N - hp.toRDCDSParams.omega) + D.card + 1 ≤ hp.G₁) :
    (hp.toRDCDSParams.N - hp.toRDCDSParams.omega - D.card) ∣ hp.canonicalL := by
  rw [← hom_read_last_α hp D hJ]; exact hp.α_dvd_canonicalL _

private lemma hom_decode_apply (hp : HomParams) {B : ℕ} {F : Type u} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.specHom.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    (D : Finset (Fin hp.toRDCDSParams.N))
    (hD : D.card ≤ hp.toRDCDSParams.N - hp.toRDCDSParams.R_r) :
    let J := hp.α₁ - (hp.toRDCDSParams.N - hp.toRDCDSParams.omega) + D.card + 1
    let Avail := Finset.univ \ D
    ∃ (hJ : J ≤ hp.G₁) (dec : (∀ _ : Avail, ∀ j : Fin J,
        Fin (hp.γ ⟨j.1, j.2.trans_le hJ⟩) → F) → (Fin hp.toRDCDSParams.L → F)),
      ∀ (W : Fin hp.toRDCDSParams.L → F) (Z : HomNoiseRaw hp F),
        dec (fun n j col ↦ (homEncodeStor hp cn hB hL W Z n.1).vec
          ⟨j.1, j.2.trans_le hJ⟩ col) = W := by
  intro J Avail
  obtain ⟨hJ, dec₀, hdec₀⟩ := hom_decode hp cn hB D hD
  refine ⟨hJ, fun y ↦ (dec₀ (fun j ↦ Matrix.of fun row col ↦
      y ⟨Avail.orderEmbOfFin rfl row, Finset.orderEmbOfFin_mem Avail rfl row⟩ j col)) ∘
    Fin.cast hL, fun W Z ↦ ?_⟩
  ext idx; dsimp only [Function.comp_apply]
  have hY : (fun j : Fin J ↦ Matrix.of fun row col ↦
      (homEncodeStor hp cn hB hL W Z (Avail.orderEmbOfFin rfl row)).vec
        ⟨j.1, j.2.trans_le hJ⟩ col) =
      fun j : Fin J ↦
        (homC hp cn hB).submatrix (Avail.orderEmbOfFin rfl) id *
          scGen hp.specHom (W ∘ Fin.cast hL.symm) (toHomFullNoise hp Z)
            ⟨j.1, j.2.trans_le hJ⟩ := by
    ext j row col; dsimp only [Matrix.of_apply, homEncodeStor]
    exact homStor_submatrix_apply hp cn hB _ _ (Avail.orderEmbOfFin rfl) row
      ⟨j.1, j.2.trans_le hJ⟩ col
  rw [hY, homC_def]
  exact (congrFun (hdec₀ (W ∘ Fin.cast hL.symm) (toHomFullNoise hp Z)) (Fin.cast hL idx)).trans
    (congrArg W (Fin.ext rfl))

/-- Achievability of `ReadStep` for `HomParams`: for any dropout set `D` with `D.card ≤ N - R_r`,
`homStorageState` supports a `ReadStep` with `r.drop = D` and
`r.downloadCost = minDownloadLP hp.toRDCDSParams D`. -/
theorem homReadStep_exists (hp : HomParams) {B : ℕ} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.specHom.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → (Fin hp.toRDCDSParams.L → F)) (Z : Ω → HomNoiseRaw hp F)
    (hmeas : Measurable (fun ω ↦ (W ω, Z ω)))
    (hunif : P.map (fun ω ↦ (W ω, Z ω)) = (PMF.uniformFintype (HomStateSpace hp F)).toMeasure)
    (D : Finset (Fin hp.toRDCDSParams.N))
    (hD : D.card ≤ hp.toRDCDSParams.N - hp.toRDCDSParams.R_r) :
    let st := homStorageState hp cn hB hL P W Z hmeas hunif
    ∃ (Download : Fin hp.toRDCDSParams.N → Type u) (_ : ∀ n, Fintype (Download n))
      (_ : ∀ n, MeasurableSpace (Download n)) (_ : ∀ n, MeasurableSingletonClass (Download n))
      (r : ReadStep st st Download),
      r.drop = D ∧ r.downloadCost = minDownloadLP hp.toRDCDSParams D := by
  intro st
  let p := hp.toRDCDSParams
  have hsec : ∀ 𝒳 : Finset (Fin p.N), Disjoint 𝒳 D → 𝒳.card = p.omega →
      mutualInfoRV (fun ω (n : 𝒳) ↦ st.stor n.1 ω) st.msg P = 0 :=
    fun 𝒳 _ h𝒳 ↦ homStorageState_omega_secure hp cn hB hL P W Z hmeas hunif 𝒳 h𝒳
  obtain ⟨hJ, dec, hdec⟩ := hom_decode_apply hp cn hB hL D hD
  let J := hp.α₁ - (p.N - p.omega) + D.card + 1
  let Download : Fin hp.toRDCDSParams.N → Type u :=
    fun _ ↦ ∀ j : Fin J, Fin (hp.γ ⟨j.1, j.2.trans_le hJ⟩) → F
  let instF : ∀ n, Fintype (Download n) := fun _ ↦ Pi.instFintype
  let instM : ∀ n, MeasurableSpace (Download n) := fun _ ↦ MeasurableSpace.pi
  let instS : ∀ n, MeasurableSingletonClass (Download n) := fun _ ↦ inferInstance
  let extractDl : ∀ n : Fin hp.toRDCDSParams.N, HomStorage hp F n → Download n := fun _ s j col ↦
    s.vec ⟨j.1, j.2.trans_le hJ⟩ col
  let r : @ReadStep hp.toRDCDSParams F _ _ _ _ Ω _ P _ (HomStorage hp F) _ _ _ st st Download
      instF instM instS :=
    { drop := D
      drop_card_le := hD
      dl := fun n ω ↦ extractDl n (st.stor n ω)
      measurable_dl := fun n ↦
        (@measurable_of_finite_singleton (HomStorage hp F n) (Download n)
          (@Finite.of_fintype _ (instFintypeHomStorage hp F n))
          (instMeasurableSpaceHomStorage hp F n) (instMeasurableSingletonClassHomStorage hp F n)
          (instM n) (extractDl n)).comp (st.measurable_stor n)
      det := fun n _ ↦ @condEntropyRVReal_comp_self Ω (Download n) (HomStorage hp F n)
        _ (instF n) (instFintypeHomStorage hp F n) (instM n) (instS n)
        (instMeasurableSpaceHomStorage hp F n) (instMeasurableSingletonClassHomStorage hp F n)
        (extractDl n) (st.stor n) P _
        (@measurable_of_finite_singleton (HomStorage hp F n) (Download n)
          (@Finite.of_fintype _ (instFintypeHomStorage hp F n))
          (instMeasurableSpaceHomStorage hp F n) (instMeasurableSingletonClassHomStorage hp F n)
          (instM n) (extractDl n))
        (st.measurable_stor n).aemeasurable
      correct := by
        let Avail := Finset.univ \ D
        have hcomp : st.msg = dec ∘ (fun ω (n : Avail) ↦ extractDl n.1 (st.stor n.1 ω)) := by
          funext ω; exact (hdec (W ω) (Z ω)).symm
        have hdl_meas : Measurable (fun ω (n : Avail) ↦ extractDl n.1 (st.stor n.1 ω)) :=
          (measurable_of_finite_singleton
            (fun st_sp : HomStateSpace hp F ↦ fun (n : Avail) ↦
              extractDl n.1 (homEncodeStor hp cn hB hL st_sp.1 st_sp.2 n.1))).comp hmeas
        exact (congrArg (fun f ↦ condEntropyRVReal f _ P) hcomp).trans
          (condEntropyRVReal_comp_self (measurable_of_finite_singleton dec) hdl_meas.aemeasurable)
      stor_eq := fun _ ↦ rfl
      msg_eq := rfl }
  refine ⟨Download, instF, instM, instS, r, rfl,
    le_antisymm ?_ (downloadCost_ge_minDownloadLP_of_security r hsec)⟩
  rw [ReadStep.downloadCost_def, minDownloadLP_eq_of_ge hp.hKcS hp.hKcRr hD]
  have hω := hp.omega_eq; have hKcRr := hp.hKcRr
  have hKc := p.Kc_pos; have hRrN := p.hRr_le
  let den : ℕ := p.N - p.omega - D.card
  have hden_pos : 0 < den := by dsimp only [den, p] at *; omega
  have hden_real : (den : ℝ) = (p.N : ℝ) - p.R_r + p.K_c - D.card := by
    have h1 : p.omega ≤ p.N := by dsimp only [p]; have := hp.toRDCDSParams.omega_lt_N; omega
    have h2 : D.card ≤ p.N - p.omega := by dsimp only [p] at *; omega
    have hω_real : (p.omega : ℝ) = (p.R_r : ℝ) - p.K_c := by rw [hω, Nat.cast_sub hKcRr]
    dsimp only [den]; rw [Nat.cast_sub h2, Nat.cast_sub h1, hω_real]; ring
  rw [← hden_real]
  exact @hom_commCost_le_div p F _ _ Ω _ P _ D Download instF instM instS r.dl den hden_pos
    (hL ▸ hom_read_dvd hp D hJ) fun n _ ↦ by rw [card_pi_fin_fun, hom_read_sum_γ hp D hJ, hL]

end HomRead

/-! ### 3. Homogeneous Update Operation Achievability -/

section HomUpdate

/-- Raw update randomness `(Δ, Z_sec)` for the homogeneous update scheme with dropout set `D` and
security level `X`. -/
abbrev HomUpdateRand (hp : HomParams) (F : Type u) (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ)
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) : Type u :=
  (Fin hp.toRDCDSParams.L → F) ×
    (∀ j : Fin (homG₁ hp D X), Fin X → Fin (hp.γ ⟨j.1, j.2.trans_le (homG₁_le hp hDX)⟩) → F)

/-- Converts raw security noise in `HomUpdateRand` into matrix family `HomSecNoise`. -/
def toHomSecNoise (hp : HomParams) {F : Type u} {D : Finset (Fin hp.toRDCDSParams.N)}
    {X : ℕ} (hDX : D.card + X ≤ hp.toRDCDSParams.omega)
    (Z_sec : ∀ j : Fin (homG₁ hp D X), Fin X →
      Fin (hp.γ ⟨j.1, j.2.trans_le (homG₁_le hp hDX)⟩) → F) :
    HomSecNoise hp D X hDX F :=
  fun j ↦ Matrix.of (Z_sec j)

private lemma toHomSecNoise_bijective (hp : HomParams) {F : Type u}
    {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ} (hDX : D.card + X ≤ hp.toRDCDSParams.omega) :
    Function.Bijective (toHomSecNoise hp (F := F) hDX) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun Z j r c ↦ Z j r c, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- State increment `(Δ, Z_upd)` in `HomStateSpace hp F` generated from update randomness
`u : HomUpdateRand hp F D X hDX`. -/
def homStepNoise (hp : HomParams) {B : ℕ} {F : Type u} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.specHom.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ) (hDX : D.card + X ≤ hp.toRDCDSParams.omega)
    (u : HomUpdateRand hp F D X hDX) : HomStateSpace hp F :=
  (u.1, ofHomFullNoise hp (homUpdateNoise hp cn hB D X hDX (u.1 ∘ Fin.cast hL.symm)
    (toHomSecNoise hp hDX u.2)))

private def homEncodeUl (hp : HomParams) {B : ℕ} {F : Type u} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.specHom.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ) (hDX : D.card + X ≤ hp.toRDCDSParams.omega)
    (u : HomUpdateRand hp F D X hDX) (n : Fin hp.toRDCDSParams.N) :
    ∀ j : Fin (homG₁ hp D X), Fin (hp.γ ⟨j.1, j.2.trans_le (homG₁_le hp hDX)⟩) → F :=
  fun j col ↦ homStor hp cn hB (u.1 ∘ Fin.cast hL.symm)
    (homUpdateNoise hp cn hB D X hDX (u.1 ∘ Fin.cast hL.symm) (toHomSecNoise hp hDX u.2)) n
    ⟨j.1, j.2.trans_le (homG₁_le hp hDX)⟩ col

private lemma homStor_homUpdateNoise (hp : HomParams) {B : ℕ} {F : Type*} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.specHom.R_rows ≤ B)
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ) (hDX : D.card + X ≤ hp.toRDCDSParams.omega)
    (Δ : Fin hp.canonicalL → F) (Z_sec : HomSecNoise hp D X hDX F)
    (n : Fin hp.toRDCDSParams.N) (j : Fin hp.G₁) (col : Fin (hp.γ j)) :
    homStor hp cn hB Δ (homUpdateNoise hp cn hB D X hDX Δ Z_sec) n j col =
      (homC hp cn hB *
        scGen hp.specHom Δ (homUpdateNoise hp cn hB D X hDX Δ Z_sec) j) n col := by
  let Z : ScFullNoise hp.specHom F := homUpdateNoise hp cn hB D X hDX Δ Z_sec
  exact congrFun (congrFun (homStor_def hp cn hB Δ Z n) j) col

/-- Adding an independent `homStepNoise` increment preserves measurability and uniformity of the
state-randomness variable `S₀` on `HomStateSpace hp F`. -/
lemma homState_add_uniform (hp : HomParams) {B : ℕ} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.specHom.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ) (hDX : D.card + X ≤ hp.toRDCDSParams.omega)
    (S₀ : Ω → HomStateSpace hp F) (U : Ω → HomUpdateRand hp F D X hDX)
    (hS₀_meas : Measurable S₀) (hU_meas : Measurable U)
    (hS₀_unif : P.map S₀ = (PMF.uniformFintype (HomStateSpace hp F)).toMeasure)
    (hindep : S₀ ⟂ᵢ[P] U) :
    let S₁ := fun ω ↦ S₀ ω + homStepNoise hp cn hB hL D X hDX (U ω)
    Measurable S₁ ∧ P.map S₁ = (PMF.uniformFintype (HomStateSpace hp F)).toMeasure := by
  intro S₁
  let step : Ω → HomStateSpace hp F := fun ω ↦ homStepNoise hp cn hB hL D X hDX (U ω)
  have hstep_meas : Measurable step :=
    (measurable_of_finite_singleton (homStepNoise hp cn hB hL D X hDX)).comp hU_meas
  have hS₁_meas : Measurable S₁ :=
    (measurable_of_finite_singleton
      (fun p : HomStateSpace hp F × HomStateSpace hp F ↦ p.1 + p.2)).comp
      (hS₀_meas.prodMk hstep_meas)
  have hindep_step : (fun ω ↦ (U ω, step ω)) ⟂ᵢ[P] S₀ :=
    hindep.symm.comp
      (measurable_id.prodMk (measurable_of_finite_singleton (homStepNoise hp cn hB hL D X hDX)))
      measurable_id
  have hadd_unif := (map_add_and_indepFun_of_uniform_indepFun
    hU_meas.aemeasurable hstep_meas.aemeasurable hS₀_meas.aemeasurable hS₀_unif hindep_step).1
  have hcomm : S₁ = fun ω ↦ step ω + S₀ ω := funext fun ω ↦ add_comm _ _
  exact ⟨hS₁_meas, hcomm ▸ hadd_unif⟩

/-- Achievability of `UpdateStep` for `HomParams`: given an independent uniform update randomness
`U : Ω → HomUpdateRand hp F D X hDX`, adding `homStepNoise` produces a valid uniform next state
`st₁` and an `X`-secure `UpdateStep` with `u.drop = D`, `u.X = X`, and
`u.uploadCost = minUploadLP hp.toRDCDSParams D X`. -/
theorem homUpdateStep_exists (hp : HomParams) {B : ℕ} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.specHom.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ) (hDX : D.card + X ≤ hp.toRDCDSParams.omega)
    (S₀ : Ω → HomStateSpace hp F) (U : Ω → HomUpdateRand hp F D X hDX)
    (hS₀_meas : Measurable S₀) (hU_meas : Measurable U)
    (hS₀_unif : P.map S₀ = (PMF.uniformFintype (HomStateSpace hp F)).toMeasure)
    (hU_unif : P.map U = (PMF.uniformFintype (HomUpdateRand hp F D X hDX)).toMeasure)
    (hindep : S₀ ⟂ᵢ[P] U) :
    let S₁ := fun ω ↦ S₀ ω + homStepNoise hp cn hB hL D X hDX (U ω)
    let hS₁ := homState_add_uniform hp cn hB hL P D X hDX S₀ U hS₀_meas hU_meas hS₀_unif hindep
    let st₀ := homStorageState hp cn hB hL P (fun ω ↦ (S₀ ω).1) (fun ω ↦ (S₀ ω).2)
      hS₀_meas hS₀_unif
    let st₁ := homStorageState hp cn hB hL P (fun ω ↦ (S₁ ω).1) (fun ω ↦ (S₁ ω).2)
      hS₁.1 hS₁.2
    ∃ (Upload : Fin hp.toRDCDSParams.N → Type u) (_ : ∀ n, Fintype (Upload n))
      (_ : ∀ n, MeasurableSpace (Upload n)) (_ : ∀ n, MeasurableSingletonClass (Upload n))
      (u : UpdateStep st₀ st₁ Upload),
      u.drop = D ∧ u.X = X ∧ u.uploadCost = minUploadLP hp.toRDCDSParams D X := by
  intro S₁ hS₁ st₀ st₁
  let p := hp.toRDCDSParams
  let Upload : Fin hp.toRDCDSParams.N → Type u :=
    fun _ ↦ ∀ j : Fin (homG₁ hp D X), Fin (hp.γ ⟨j.1, j.2.trans_le (homG₁_le hp hDX)⟩) → F
  let instF : ∀ n, Fintype (Upload n) := fun _ ↦ Pi.instFintype
  let instM : ∀ n, MeasurableSpace (Upload n) := fun _ ↦ MeasurableSpace.pi
  let instS : ∀ n, MeasurableSingletonClass (Upload n) := fun _ ↦ inferInstance
  have hΔ_meas : Measurable (fun ω ↦ (U ω).1) := measurable_fst.comp hU_meas
  have hZsec_meas : Measurable (fun ω ↦ (U ω).2) := measurable_snd.comp hU_meas
  have hΔ_unif : P.map (fun ω ↦ (U ω).1) =
      (PMF.uniformFintype (Fin hp.toRDCDSParams.L → F)).toMeasure :=
    (indepFun_of_map_prod_eq_uniformFintype hΔ_meas.aemeasurable hZsec_meas.aemeasurable hU_unif).1
  have hul_meas : ∀ n, Measurable (fun ω ↦ homEncodeUl hp cn hB hL D X hDX (U ω) n) := fun n ↦
    (@measurable_of_finite_singleton (HomUpdateRand hp F D X hDX) (Upload n)
      inferInstance inferInstance inferInstance (instM n)
      (fun u ↦ homEncodeUl hp cn hB hL D X hDX u n)).comp hU_meas
  have hstor_split : ∀ (n : Fin hp.toRDCDSParams.N) (ω : Ω) (j : Fin hp.G₁) (col : Fin (hp.γ j)),
      (st₁.stor n ω).vec j col = (st₀.stor n ω).vec j col +
        homStor hp cn hB ((U ω).1 ∘ Fin.cast hL.symm)
          (homUpdateNoise hp cn hB D X hDX ((U ω).1 ∘ Fin.cast hL.symm)
            (toHomSecNoise hp hDX (U ω).2)) n j col := fun n ω j col ↦ by
    dsimp only [st₁, st₀, S₁, homStorageState, homEncodeStor, homStepNoise]
    let Z_upd : ScFullNoise hp.specHom F := homUpdateNoise hp cn hB D X hDX
      ((U ω).1 ∘ Fin.cast hL.symm) (toHomSecNoise hp hDX (U ω).2)
    have hW : (((S₀ ω).1 + (U ω).1) ∘ Fin.cast hL.symm) =
        ((S₀ ω).1 ∘ Fin.cast hL.symm) + ((U ω).1 ∘ Fin.cast hL.symm) := rfl
    change homStor hp cn hB (((S₀ ω).1 + (U ω).1) ∘ Fin.cast hL.symm)
      (toHomFullNoise hp ((S₀ ω).2 + ofHomFullNoise hp Z_upd)) n j col = _
    rw [hW, toHomFullNoise_add, toHomFullNoise_ofHomFullNoise, homStor_add]; rfl
  let u : @UpdateStep hp.toRDCDSParams F _ _ _ _ Ω _ P _ (HomStorage hp F) _ _ _ st₀ st₁ Upload
      instF instM instS :=
    { drop := D
      X := X
      X_lt := by have := hp.toRDCDSParams.omega_lt_Rr; omega
      incr := fun ω ↦ (U ω).1
      measurable_incr := hΔ_meas
      unif_incr := hΔ_unif
      ul := fun n ω ↦ homEncodeUl hp cn hB hL D X hDX (U ω) n
      measurable_ul := hul_meas
      correct := fun _ ↦ rfl
      xSecure := fun 𝒳 hdisj h𝒳 ↦ by
        let Obs := ∀ j : Fin (homG₁ hp D X),
          Matrix (Fin X) (Fin (hp.γ ⟨j.1, j.2.trans_le (homG₁_le hp hDX)⟩)) F
        let φ : (Fin hp.toRDCDSParams.L → F) →
            (∀ j : Fin (homG₁ hp D X), Fin X →
              Fin (hp.γ ⟨j.1, j.2.trans_le (homG₁_le hp hDX)⟩) → F) → Obs :=
          fun Δ₀ Z₀ j ↦ (homC hp cn hB).submatrix (𝒳.orderEmbOfFin h𝒳) id *
            scGen hp.specHom (Δ₀ ∘ Fin.cast hL.symm)
              (homUpdateNoise hp cn hB D X hDX (Δ₀ ∘ Fin.cast hL.symm)
                (toHomSecNoise hp hDX Z₀)) ⟨j.1, j.2.trans_le (homG₁_le hp hDX)⟩
        have hφ_bij : ∀ Δ₀, Function.Bijective (φ Δ₀) := fun Δ₀ ↦
          (hom_scGen_sec_bijective hp cn hB D X hDX 𝒳 hdisj h𝒳 (Δ₀ ∘ Fin.cast hL.symm)).comp
            (toHomSecNoise_bijective hp hDX)
        have hmap_U : P.map (fun ω ↦ ((U ω).1, (U ω).2)) =
            (P.map (fun ω ↦ (U ω).1)).prod
              (PMF.uniformFintype (∀ j : Fin (homG₁ hp D X), Fin X →
                Fin (hp.γ ⟨j.1, j.2.trans_le (homG₁_le hp hDX)⟩) → F)).toMeasure := by
          rw [hΔ_unif, hU_unif, uniformFintype_toMeasure_prod]
        let _ : MeasurableSpace Obs := ⊤
        let _ : MeasurableSingletonClass Obs := ⟨fun _ ↦ trivial⟩
        obtain ⟨_, _, hI⟩ := indepFun_of_bij_uniform hΔ_meas.aemeasurable hZsec_meas.aemeasurable
          hmap_U hφ_bij
          (measurable_of_finite_singleton (fun q : HomUpdateRand hp F D X hDX ↦ φ q.1 q.2))
        let extract : Obs → (∀ n : 𝒳, Upload n.1) := fun obs n j col ↦
          obs j ((𝒳.orderIsoOfFin h𝒳).symm n) col
        have hextract_eq : (fun ω (n : 𝒳) ↦ homEncodeUl hp cn hB hL D X hDX (U ω) n.1) =
            fun ω ↦ extract (φ (U ω).1 (U ω).2) := by
          funext ω n j col
          have hidx : 𝒳.orderEmbOfFin h𝒳 ((𝒳.orderIsoOfFin h𝒳).symm n) = n.1 :=
            congrArg Subtype.val ((𝒳.orderIsoOfFin h𝒳).apply_symm_apply n)
          dsimp only [homEncodeUl, extract, φ]
          let Z_upd : ScFullNoise hp.specHom F := homUpdateNoise hp cn hB D X hDX
            ((U ω).1 ∘ Fin.cast hL.symm) (toHomSecNoise hp hDX (U ω).2)
          rw [← hidx]
          exact homStor_submatrix_apply hp cn hB _ Z_upd (𝒳.orderEmbOfFin h𝒳)
            ((𝒳.orderIsoOfFin h𝒳).symm n) ⟨j.1, j.2.trans_le (homG₁_le hp hDX)⟩ col
        rw [hextract_eq]
        have hφ_meas : Measurable (fun ω ↦ φ (U ω).1 (U ω).2) :=
          (measurable_of_finite_singleton
            (fun q : HomUpdateRand hp F D X hDX ↦ φ q.1 q.2)).comp hU_meas
        exact mutualInfoRV_comp_right_eq_zero hΔ_meas.aemeasurable hφ_meas.aemeasurable
          (measurable_of_finite_singleton extract) hI
      stor_trans := fun n _ ↦ by
        let applyUl : HomStorage hp F n × Upload n → HomStorage hp F n := fun q ↦
          ⟨fun j col ↦ q.1.vec j col + if hj : j.1 < homG₁ hp D X then q.2 ⟨j.1, hj⟩ col else 0⟩
        have hcomp : st₁.stor n = applyUl ∘
            (fun ω ↦ (st₀.stor n ω, homEncodeUl hp cn hB hL D X hDX (U ω) n)) := by
          funext ω; refine HomStorage.ext ?_; funext j col
          rw [hstor_split n ω j col]; dsimp only [Function.comp_apply, applyUl]
          split_ifs with hj
          · rfl
          · have hge : homG₁ hp D X ≤ j.1 := not_lt.1 hj
            rw [homStor_homUpdateNoise, hom_scGen_zero_of_ge hp cn hB D X hDX _ _ j hge,
              Matrix.mul_zero]; rfl
        rw [hcomp]
        exact condEntropyRVReal_comp_self (measurable_of_finite_singleton applyUl)
          ((st₀.measurable_stor n).prodMk (hul_meas n)).aemeasurable
      stor_drop := fun n hn ↦ by
        funext ω; refine HomStorage.ext ?_; funext j col
        rw [hstor_split n ω j col, homStor_homUpdateNoise]
        have hdrop0 := congrFun (hom_scGen_drop_zero hp cn hB D X hDX
          ((U ω).1 ∘ Fin.cast hL.symm) (toHomSecNoise hp hDX (U ω).2) j hn) col
        rw [hdrop0]; exact add_zero _
      indep := by
        let fU : HomUpdateRand hp F D X hDX →
            (Fin hp.toRDCDSParams.L → F) × (∀ n : ↥(Finset.univ \ D), Upload n.1) := fun q ↦
          (q.1, fun n ↦ homEncodeUl hp cn hB hL D X hDX q n.1)
        let fS : HomStateSpace hp F → (∀ n : Fin hp.toRDCDSParams.N, HomStorage hp F n) :=
          fun q n ↦ homEncodeStor hp cn hB hL q.1 q.2 n
        have hfU : Measurable fU := measurable_of_finite_singleton fU
        have hfS : Measurable fS := measurable_of_finite_singleton fS
        exact (mutualInfoRV_eq_zero_iff_indepFun
          (hfU.comp hU_meas).aemeasurable (hfS.comp hS₀_meas).aemeasurable).2
          (hindep.symm.comp hfU hfS) }
  refine ⟨Upload, instF, instM, instS, u, rfl, rfl,
    le_antisymm ?_ (uploadCost_ge_minUploadLP u)⟩
  rw [UpdateStep.uploadCost_def, minUploadLP_eq_of_ge hp.hKcS hp.hKcRr hDX]
  have hω := hp.omega_eq; have hKcRr := hp.hKcRr; have hKc := p.Kc_pos
  let den : ℕ := p.R_r - D.card - X
  have hden_pos : 0 < den := by dsimp only [den, p] at *; omega
  have hden_real : (den : ℝ) = (p.R_r : ℝ) - D.card - X := by
    have h1 : D.card ≤ p.R_r := by dsimp only [p] at *; omega
    have h2 : X ≤ p.R_r - D.card := by dsimp only [p] at *; omega
    dsimp only [den]; rw [Nat.cast_sub h2, Nat.cast_sub h1]
  rw [← hden_real]
  exact @hom_commCost_le_div p F _ _ Ω _ P _ D Upload instF instM instS u.ul den hden_pos
    (hL ▸ hom_dvd_canonicalL hp hDX) fun n _ ↦ by rw [card_pi_fin_fun, hom_sum_γ hp hDX, hL]

end HomUpdate

/-! ### 4. Homogeneous Update Threshold and Infinite-Horizon Trajectory Achievability -/

section HomThresholdAndTrajectory

/-- Achievability of the tight update threshold `R_u = N - Ω + X` for `HomParams` whenever
`L = hp.canonicalL`, `N + hp.specHom.R_rows ≤ |F|`, and `X ≤ Ω`. -/
theorem hom_hasUpdateThreshold (hp : HomParams) {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    (hcard : hp.toRDCDSParams.N + hp.specHom.R_rows ≤ Fintype.card F)
    {X : ℕ} (hX : X ≤ hp.toRDCDSParams.omega) :
    HasUpdateThreshold hp.toRDCDSParams F X (hp.toRDCDSParams.N - hp.toRDCDSParams.omega + X) := by
  rw [hasUpdateThreshold_def]
  have hωRr := hp.toRDCDSParams.omega_lt_Rr
  have hωN := hp.toRDCDSParams.omega_lt_N
  refine ⟨by omega, by omega, fun D hD ↦ ?_⟩
  have hD_le_N : D.card ≤ hp.toRDCDSParams.N := by simpa using Finset.card_le_univ D
  have hDX : D.card + X ≤ hp.toRDCDSParams.omega := by omega
  obtain ⟨cn⟩ := CauchyNodes.exists_of_card_le hcard
  let Ω := HomStateSpace hp F × HomUpdateRand hp F D X hDX
  let P : Measure Ω := (PMF.uniformFintype Ω).toMeasure
  have hprod : P.map (fun ω : Ω ↦ (ω.1, ω.2)) = (PMF.uniformFintype Ω).toMeasure :=
    Measure.map_id (μ := P)
  obtain ⟨hS₀_unif, hU_unif, hindep⟩ := indepFun_of_map_prod_eq_uniformFintype
    measurable_fst.aemeasurable measurable_snd.aemeasurable hprod
  obtain ⟨Upload, instF, instM, instS, u, hdrop, hXeq, _⟩ := homUpdateStep_exists hp cn le_rfl hL
    P D X hDX Prod.fst Prod.snd measurable_fst measurable_snd hS₀_unif hU_unif hindep
  exact ⟨Ω, inferInstance, P, inferInstance, HomStorage hp F, inferInstance, inferInstance,
    inferInstance, _, _, Upload, instF, instM, instS, u, hdrop, hXeq⟩

private def homOpRand (hp : HomParams) (F : Type u) : OpSpec hp.toRDCDSParams → Type u
  | .read _ _ => PUnit.{u + 1}
  | .update D X hDX => HomUpdateRand hp F D X hDX

private instance instFintypeHomOpRand (hp : HomParams) (F : Type u) [Fintype F] :
    (op : OpSpec hp.toRDCDSParams) → Fintype (homOpRand hp F op)
  | .read _ _ => (inferInstance : Fintype PUnit.{u + 1})
  | .update D X hDX => (inferInstance : Fintype (HomUpdateRand hp F D X hDX))

private instance instNonemptyHomOpRand (hp : HomParams) (F : Type u) [Nonempty F] :
    (op : OpSpec hp.toRDCDSParams) → Nonempty (homOpRand hp F op)
  | .read _ _ => (inferInstance : Nonempty PUnit.{u + 1})
  | .update D X hDX => (inferInstance : Nonempty (HomUpdateRand hp F D X hDX))

private instance instMeasurableSpaceHomOpRand (hp : HomParams) (F : Type u) [MeasurableSpace F] :
    (op : OpSpec hp.toRDCDSParams) → MeasurableSpace (homOpRand hp F op)
  | .read _ _ => ⊤
  | .update D X hDX => (inferInstance : MeasurableSpace (HomUpdateRand hp F D X hDX))

private instance instMeasurableSingletonClassHomOpRand (hp : HomParams) (F : Type u)
    [MeasurableSpace F] [MeasurableSingletonClass F] :
    (op : OpSpec hp.toRDCDSParams) → MeasurableSingletonClass (homOpRand hp F op)
  | .read _ _ => ⟨fun _ ↦ trivial⟩
  | .update D X hDX => (inferInstance : MeasurableSingletonClass (HomUpdateRand hp F D X hDX))

private def homOpNext (hp : HomParams) {B : ℕ} {F : Type u} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.specHom.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL) (s : HomStateSpace hp F) :
    (op : OpSpec hp.toRDCDSParams) → homOpRand hp F op → HomStateSpace hp F
  | .read _ _, _ => s
  | .update D X hDX, u => s + homStepNoise hp cn hB hL D X hDX u

private lemma homOpNext_unif (hp : HomParams) {B : ℕ} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.specHom.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (op : OpSpec hp.toRDCDSParams) (S₀ : Ω → HomStateSpace hp F) (U : Ω → homOpRand hp F op)
    (hS₀_meas : Measurable S₀) (hU_meas : Measurable U)
    (hS₀_unif : P.map S₀ = (PMF.uniformFintype (HomStateSpace hp F)).toMeasure)
    (hindep : S₀ ⟂ᵢ[P] U) :
    P.map (fun ω ↦ homOpNext hp cn hB hL (S₀ ω) op (U ω)) =
      (PMF.uniformFintype (HomStateSpace hp F)).toMeasure := by
  cases op with
  | read _ _ => exact hS₀_unif
  | update D X hDX =>
    exact (homState_add_uniform hp cn hB hL P D X hDX S₀ U hS₀_meas hU_meas hS₀_unif hindep).2

private lemma homOpStep_exists (hp : HomParams) {B : ℕ} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.specHom.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (op : OpSpec hp.toRDCDSParams) (S₀ : Ω → HomStateSpace hp F) (U : Ω → homOpRand hp F op)
    (hS₀_meas : Measurable S₀) (hU_meas : Measurable U)
    (hS₀_unif : P.map S₀ = (PMF.uniformFintype (HomStateSpace hp F)).toMeasure)
    (hU_unif : P.map U = (PMF.uniformFintype (homOpRand hp F op)).toMeasure)
    (hindep : S₀ ⟂ᵢ[P] U)
    (hS₁_meas : Measurable (fun ω ↦ homOpNext hp cn hB hL (S₀ ω) op (U ω))) :
    let S₁ := fun ω ↦ homOpNext hp cn hB hL (S₀ ω) op (U ω)
    let hS₁_unif := homOpNext_unif hp cn hB hL P op S₀ U hS₀_meas hU_meas hS₀_unif hindep
    let st₀ := homStorageState hp cn hB hL P (fun ω ↦ (S₀ ω).1) (fun ω ↦ (S₀ ω).2)
      hS₀_meas hS₀_unif
    let st₁ := homStorageState hp cn hB hL P (fun ω ↦ (S₁ ω).1) (fun ω ↦ (S₁ ω).2)
      hS₁_meas hS₁_unif
    ∃ step : OperationStep.{u, v, u, u} st₀ st₁, op.matchesOptimal step := by
  cases op with
  | read D hD =>
    obtain ⟨_, _, _, _, r, hr⟩ := homReadStep_exists hp cn hB hL P
      (fun ω ↦ (S₀ ω).1) (fun ω ↦ (S₀ ω).2) hS₀_meas hS₀_unif D hD
    exact ⟨OperationStep.read r, hr⟩
  | update D X hDX =>
    obtain ⟨_, _, _, _, u, hu⟩ := homUpdateStep_exists hp cn hB hL P D X hDX S₀ U
      hS₀_meas hU_meas hS₀_unif hU_unif hindep
    exact ⟨OperationStep.update u, hu⟩

private def homStepSpace (hp : HomParams) (F : Type u) (ops : ℕ → OpSpec hp.toRDCDSParams) :
    ℕ → Type u
  | 0 => HomStateSpace hp F
  | t + 1 => homOpRand hp F (ops t)

private instance instFintypeHomStepSpace (hp : HomParams) (F : Type u) [Fintype F]
    (ops : ℕ → OpSpec hp.toRDCDSParams) : (t : ℕ) → Fintype (homStepSpace hp F ops t)
  | 0 => (inferInstance : Fintype (HomStateSpace hp F))
  | t + 1 => instFintypeHomOpRand hp F (ops t)

private instance instNonemptyHomStepSpace (hp : HomParams) (F : Type u) [Nonempty F]
    (ops : ℕ → OpSpec hp.toRDCDSParams) : (t : ℕ) → Nonempty (homStepSpace hp F ops t)
  | 0 => (inferInstance : Nonempty (HomStateSpace hp F))
  | t + 1 => instNonemptyHomOpRand hp F (ops t)

private instance instMeasurableSpaceHomStepSpace (hp : HomParams) (F : Type u)
    [MeasurableSpace F] (ops : ℕ → OpSpec hp.toRDCDSParams) :
    (t : ℕ) → MeasurableSpace (homStepSpace hp F ops t)
  | 0 => (inferInstance : MeasurableSpace (HomStateSpace hp F))
  | t + 1 => instMeasurableSpaceHomOpRand hp F (ops t)

private instance instMeasurableSingletonClassHomStepSpace (hp : HomParams) (F : Type u)
    [MeasurableSpace F] [MeasurableSingletonClass F] (ops : ℕ → OpSpec hp.toRDCDSParams) :
    (t : ℕ) → MeasurableSingletonClass (homStepSpace hp F ops t)
  | 0 => (inferInstance : MeasurableSingletonClass (HomStateSpace hp F))
  | t + 1 => instMeasurableSingletonClassHomOpRand hp F (ops t)

private def homPrefixState (hp : HomParams) {B : ℕ} {F : Type u} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.specHom.R_rows ≤ B)
    (hL : hp.toRDCDSParams.L = hp.canonicalL) (ops : ℕ → OpSpec hp.toRDCDSParams) :
    (t : ℕ) → (∀ i : Finset.Iic t, homStepSpace hp F ops i) → HomStateSpace hp F
  | 0, f => f ⟨0, Finset.mem_Iic.2 le_rfl⟩
  | t + 1, f => homOpNext hp cn hB hL
      (homPrefixState hp cn hB hL ops t (fun i ↦
        f ⟨i.1, Finset.mem_Iic.2 ((Finset.mem_Iic.1 i.2).trans (Nat.le_succ t))⟩))
      (ops t) (f ⟨t + 1, Finset.mem_Iic.2 le_rfl⟩)

/-- Infinite-horizon operational trajectory achievability for `HomParams`: for any sequence of read
and update requests `ops : ℕ → OpSpec hp.toRDCDSParams`, there exists a probability space and an
`RDCDSTrajectory` executing every requested operation at its exact LP-optimal communication cost,
maintaining `p.omega`-security and the uniform `L / K_c` storage bound across all servers at every
time slot `t : ℕ`. -/
theorem hom_trajectory_achievability (hp : HomParams) {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (hL : hp.toRDCDSParams.L = hp.canonicalL)
    (hcard : hp.toRDCDSParams.N + hp.specHom.R_rows ≤ Fintype.card F)
    (ops : ℕ → OpSpec hp.toRDCDSParams) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Storage : Fin hp.toRDCDSParams.N → Type u) (_ : ∀ n, Fintype (Storage n))
      (_ : ∀ n, MeasurableSpace (Storage n)) (_ : ∀ n, MeasurableSingletonClass (Storage n))
      (traj : RDCDSTrajectory.{u, u, u, u} hp.toRDCDSParams F Ω P Storage),
      (∀ t : ℕ, (ops t).matchesOptimal (traj.step t)) ∧
      (∀ t : ℕ, ∀ 𝒳 : Finset (Fin hp.toRDCDSParams.N), 𝒳.card = hp.toRDCDSParams.omega →
        mutualInfoRV (fun ω (n : 𝒳) ↦ (traj.state t).stor n.1 ω)
          (traj.state t).msg P = 0) ∧
      (∀ t : ℕ, ∀ n : Fin hp.toRDCDSParams.N,
        shannonEntropyRVReal ((traj.state t).stor n) P / Real.log (Fintype.card F) ≤
          (hp.toRDCDSParams.L : ℝ) / hp.toRDCDSParams.K_c) := by
  obtain ⟨cn⟩ := CauchyNodes.exists_of_card_le hcard
  let X := homStepSpace hp F ops
  let Ω := ∀ t : ℕ, X t
  let P : Measure Ω := Measure.infinitePiNat (fun t ↦ (PMF.uniformFintype (X t)).toMeasure)
  obtain ⟨hprob, h0, hsteps⟩ := infinitePi_uniform_props X
  let S : ℕ → Ω → HomStateSpace hp F := fun t ω ↦
    homPrefixState hp cn le_rfl hL ops t ((Finset.Iic t).restrict ω)
  have hS_meas : ∀ t : ℕ, Measurable (S t) := fun t ↦
    (measurable_of_finite_singleton (homPrefixState hp cn le_rfl hL ops t)).comp
      (Finset.measurable_restrict (Finset.Iic t))
  have hS_indep : ∀ t : ℕ, S t ⟂ᵢ[P] (fun ω ↦ ω (t + 1)) := fun t ↦
    (hsteps t).2.2.comp
      (measurable_of_finite_singleton (homPrefixState hp cn le_rfl hL ops t)) measurable_id
  have hS_unif : ∀ t : ℕ, P.map (S t) = (PMF.uniformFintype (HomStateSpace hp F)).toMeasure := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih =>
      exact homOpNext_unif hp cn le_rfl hL P (ops t) (S t) (fun ω ↦ ω (t + 1))
        (hS_meas t) (measurable_pi_apply (t + 1)) ih (hS_indep t)
  let state : ℕ → StorageState hp.toRDCDSParams F Ω P (HomStorage hp F) := fun t ↦
    homStorageState hp cn le_rfl hL P (fun ω ↦ (S t ω).1) (fun ω ↦ (S t ω).2)
      (hS_meas t) (hS_unif t)
  have hstep_ex : ∀ t : ℕ,
      ∃ step : OperationStep.{u, u, u, u} (state t) (state (t + 1)),
        (ops t).matchesOptimal step := fun t ↦
    homOpStep_exists hp cn le_rfl hL P (ops t) (S t) (fun ω ↦ ω (t + 1))
      (hS_meas t) (measurable_pi_apply (t + 1)) (hS_unif t) (hsteps t).2.1 (hS_indep t)
      (hS_meas (t + 1))
  let traj : RDCDSTrajectory.{u, u, u, u} hp.toRDCDSParams F Ω P (HomStorage hp F) :=
    ⟨state, fun t ↦ (hstep_ex t).choose⟩
  exact ⟨Ω, inferInstance, P, hprob, HomStorage hp F, inferInstance, inferInstance, inferInstance,
    traj, fun t ↦ (hstep_ex t).choose_spec,
    fun t 𝒳 h𝒳 ↦ homStorageState_omega_secure hp cn le_rfl hL P _ _ (hS_meas t) (hS_unif t) 𝒳 h𝒳,
    fun t n ↦ homStorageState_all_storageBound hp cn le_rfl hL P _ _ (hS_meas t) (hS_unif t) n⟩

end HomThresholdAndTrajectory

end Papers.arxiv_2511_08278

end
