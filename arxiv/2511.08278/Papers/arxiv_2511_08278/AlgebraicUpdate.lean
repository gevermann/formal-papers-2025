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

public import Papers.arxiv_2511_08278.StaircaseSchemes
public import Papers.arxiv_2511_08278.ZeroForceUpdate

/-!
# Specialized Algebraic Update Scheme for Partially Constrained and Homogeneous RDCDS

Specialization of the generic staircase zero-forcing update scheme to `PSCParams` (Case 1
`D.card + X + K_c ≤ R_r` and Case 2 `R_r < D.card + X + K_c`) and `HomParams`, together with
storage vectors, row-vanishing, universal $R_r$-recoverability, active-block truncation, dropout
invariance, and $X$-security bijections (`arXiv:2511.08278v1`,
`rdcds.tex`).

## Main declarations

- **Storage vectors, row-vanishing, and universal $R_r$-recovery**: `FullNoise₁`, `FullNoise₂`,
  `SecNoise₁`, `pscC₁`, `pscC₂`, `homC`, `uncastNoise₁`, `uncastNoise₂`, `pscGen₁_zero_rows`,
  `pscGen₂_zero_rows`, `pscGen_zero_rows`, `pscGen₂_row_bound`, `pscGen₁_injective_left`,
  `pscGen₁_injective_of_decode`, `pscStor₁`, `pscStor₂`, `pscStor₁_add`, `pscStor₂_add`,
  `pscGen_recover_of_card_ge`, `homStor`, `homStor_add`, `hom_recover_of_card_ge`.
- **Partially storage-constrained update Case 1 (`D.card + X + K_c ≤ R_r`)**: `pscCase1G₁`,
  `pscCase1_sum_γ`, `pscCase1_dvd_canonicalL`, `pscUpdateCase1Noise`, `pscUpdateCase1Noise_def`,
  `pscUpdateCase1Noise_snd`, `pscUpdateCase1Noise_add`, `pscUpdateCase1Noise_zero`,
  `pscGen₁_pscUpdateCase1Noise_zero_of_ge`, `reencodedMsg_pscUpdateCase1Noise_eq_zero`,
  `pscGen₂_pscUpdateCase1Noise_eq_zero`, `pscGen₁_pscUpdateCase1Noise_drop_zero`,
  `pscGen₂_pscUpdateCase1Noise_drop_zero`, `pscGen₁_pscUpdateCase1Noise_sec_bijective`.
- **Partially storage-constrained update Case 2 (`R_r < D.card + X + K_c`)**: `pscCase2P`,
  `pscCase2P_def`, `pscCase2G₂`, `pscCase2_sum_γ'`, `pscCase2_dvd_L'`,
  `exists_uncon_sec_superset`, `pscUpdateCase2Noise`, `pscUpdateCase2Noise_def`,
  `pscUpdateCase2Noise_add`, `pscUpdateCase2Noise_zero`,
  `reencodedMsg_pscUpdateCase2Noise_eq_zero_of_ge`, `pscGen₂_pscUpdateCase2Noise_zero_of_ge`,
  `pscGen₁_pscUpdateCase2Noise_drop_zero`, `pscGen₂_pscUpdateCase2Noise_drop_zero`,
  `pscGen_pscUpdateCase2Noise_sec_bijective`.
- **Homogeneous update scheme (`K_c ≤ S`)**: `homG₁`, `hom_sum_γ`, `hom_dvd_canonicalL`,
  `homUpdateNoise`, `homUpdateNoise_def`, `homUpdateNoise_add`, `homUpdateNoise_zero`,
  `hom_scGen_zero_of_ge`, `hom_scGen_drop_zero`, `hom_scGen_sec_bijective`.

## Source correspondence

In `rdcds.tex` (`arXiv:2511.08278v1`):
- Section III (`Remark \ref{remark:homogeneous}`): `homG₁`, `homUpdateNoise`,
  `hom_scGen_zero_of_ge`, `hom_scGen_drop_zero`, `hom_scGen_sec_bijective`.
- Section V-A (`Motivating Example`, update operation): specialization of Case 2 to
  $(N, R_r, K_c, S) = (7, 5, 6, 2)$ with $|\mathcal{D}| = 1, X = 1$.
- Section V-B (`Execution of the Update Operation`, Case 1
  $|\mathcal{D}^{(t)}| + X^{(t)} \le R_r - K_c$ and Case 2
  $|\mathcal{D}^{(t)}| + X^{(t)} > R_r - K_c$): `pscUpdateCase1Noise`, `pscUpdateCase2Noise`, and
  their zero-forcing, active-block truncation, and $X$-security bijectivity theorems.

## Formalization Notes

In `rdcds.tex` (`arXiv:2511.08278v1`), Section V-B (Update Case 2):
1. At line 949, zero-padding of $\dot{\mathbf{Z}}_{i,j}^{(t)}$ is written with a comma (conjunction)
   $i \in [P^{(t)} + 1 : P], j \in [G_2^{(t)} + 1 : G_2]$ and primary width $\gamma_j$, whereas
   zero-padding applies whenever $i > P^{(t)}$ or $j > G_2^{(t)}$ and has secondary width
   $\gamma'_j$.
2. At line 954, $\mathbf{Q}_{2,n}^{(t)}$ is written as
   $\mathbf{C}(n, N - S)\dot{\mathbf{M}}_2^{(t)}$ with scalar column index $N - S$, whereas
   $\dot{\mathbf{M}}_2^{(t)}$ has $\beta'_1 = \max(N - S, 2 R_r - 2 S - 1)$ rows and requires
   column range $[\beta'_1]$ (exceeding $N - S$ when $2 R_r > N + S + 1$).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2511_08278

section SpecializedUpdate

/-- Primary noise family type for `PSCParams`. -/
abbrev FullNoise₁ (hp : PSCParams) (F : Type*) :=
  ∀ j : Fin hp.G₁, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ j)) F
/-- Secondary noise family type for `PSCParams`. -/
abbrev FullNoise₂ (hp : PSCParams) (F : Type*) :=
  Fin hp.P → ∀ k : Fin hp.G₂, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ' k)) F
/-- Primary `X`-row security noise family type for `PSCParams`. -/
abbrev SecNoise₁ (hp : PSCParams) (X : ℕ) (F : Type*) :=
  ∀ j : Fin hp.G₁, Matrix (Fin X) (Fin (hp.γ j)) F

private lemma castNoise₂_zero_of_eq (hp : PSCParams) {F : Type*} [Zero F]
    (Z₂i : ∀ k : Fin hp.G₂, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ' k)) F)
    (h : Z₂i = 0) : castNoise₂ hp Z₂i = 0 := by subst h; exact castNoise₂_zero hp

/-- Inequality `hp.G₁ ≤ hp.spec₁.G`. -/
lemma spec₁_G_le (hp : PSCParams) : hp.G₁ ≤ hp.spec₁.G := hp.spec₁_G.symm.le

/-- Definitional message-length cast from `hp.canonicalL` to `hp.spec₁.L_msg`. -/
def castMsg₁ (hp : PSCParams) {F : Type*} (W : Fin hp.canonicalL → F) : Fin hp.spec₁.L_msg → F := W
/-- Definitional message-length cast from `hp.L'` to `hp.spec₂.L_msg`. -/
def castMsg₂ (hp : PSCParams) {F : Type*} (W' : Fin hp.L' → F) : Fin hp.spec₂.L_msg → F := W'
/-- Definitional message-length cast from `hp.canonicalL` to `hp.specHom.L_msg`. -/
def castMsgHom (hp : HomParams) {F : Type*} (W : Fin hp.canonicalL → F) :
    Fin hp.specHom.L_msg → F := W
/-- Definitional security-noise cast from `hp.γ` to `hp.spec₁.γ`. -/
def castSecNoise₁ (hp : PSCParams) {X : ℕ} {F : Type*} (Z₁ : SecNoise₁ hp X F) :
    ScSecNoise hp.spec₁ X hp.G₁ (spec₁_G_le hp) F := Z₁

/-- Primary Cauchy evaluation submatrix `C₁` with `hp.spec₁.R_rows` columns. -/
def pscC₁ (hp : PSCParams) {B : ℕ} {F : Type*} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B) :
    Matrix (Fin hp.toRDCDSParams.N) (Fin hp.spec₁.R_rows) F :=
  (cauchyC cn).submatrix id (Fin.castLE hB)

/-- Secondary Cauchy evaluation submatrix `C₂` with `hp.spec₂.R_rows` columns. -/
def pscC₂ (hp : PSCParams) {B : ℕ} {F : Type*} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B) :
    Matrix (Fin hp.toRDCDSParams.N) (Fin hp.spec₂.R_rows) F :=
  (cauchyC cn).submatrix id (Fin.castLE (hp.β'_zero_le_β_zero.trans hB))

/-- Homogeneous Cauchy evaluation submatrix `C` with `hp.specHom.R_rows` columns. -/
def homC (hp : HomParams) {B : ℕ} {F : Type*} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.specHom.R_rows ≤ B) :
    Matrix (Fin hp.toRDCDSParams.N) (Fin hp.specHom.R_rows) F :=
  (cauchyC cn).submatrix id (Fin.castLE hB)

/-- Definitional unfolding of `pscC₁`. -/
lemma pscC₁_def (hp : PSCParams) {B : ℕ} {F : Type*} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B) :
    pscC₁ hp cn hB = (cauchyC cn).submatrix id (Fin.castLE hB) := rfl

/-- Definitional unfolding of `pscC₂`. -/
lemma pscC₂_def (hp : PSCParams) {B : ℕ} {F : Type*} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B) :
    pscC₂ hp cn hB = (cauchyC cn).submatrix id (Fin.castLE (hp.β'_zero_le_β_zero.trans hB)) := rfl

/-- Definitional unfolding of `homC`. -/
lemma homC_def (hp : HomParams) {B : ℕ} {F : Type*} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.specHom.R_rows ≤ B) :
    homC hp cn hB = (cauchyC cn).submatrix id (Fin.castLE hB) := rfl

/-- Converts `spec₁` noise matrices back to `Fin hp.toRDCDSParams.omega` rows. -/
def uncastNoise₁ (hp : PSCParams) {F : Type*} (Z₁ : ScFullNoise hp.spec₁ F) : FullNoise₁ hp F :=
  fun j ↦ (Z₁ j).submatrix
    (Fin.cast (by symm; rw [hp.spec₁_β j, Nat.add_sub_cancel_left])) id

/-- Entrywise evaluation of `uncastNoise₁`. -/
@[simp]
lemma uncastNoise₁_apply (hp : PSCParams) {F : Type*} (Z₁ : ScFullNoise hp.spec₁ F)
    (j : Fin hp.G₁) (r : Fin hp.toRDCDSParams.omega) (c : Fin (hp.γ j)) :
    uncastNoise₁ hp Z₁ j r c =
      Z₁ j (Fin.cast (by symm; rw [hp.spec₁_β j, Nat.add_sub_cancel_left]) r) c := rfl

/-- Converts `spec₂` noise matrices back to `Fin hp.toRDCDSParams.omega` rows. -/
def uncastNoise₂ (hp : PSCParams) {F : Type*} (Z₂i : ScFullNoise hp.spec₂ F) :
    ∀ k : Fin hp.G₂, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ' k)) F :=
  fun k ↦ (Z₂i k).submatrix
    (Fin.cast (by symm; rw [hp.spec₂_β k, Nat.add_sub_cancel_left])) id

/-- Entrywise evaluation of `uncastNoise₂`. -/
@[simp]
lemma uncastNoise₂_apply (hp : PSCParams) {F : Type*} (Z₂i : ScFullNoise hp.spec₂ F)
    (k : Fin hp.G₂) (r : Fin hp.toRDCDSParams.omega) (c : Fin (hp.γ' k)) :
    uncastNoise₂ hp Z₂i k r c =
      Z₂i k (Fin.cast (by symm; rw [hp.spec₂_β k, Nat.add_sub_cancel_left]) r) c := rfl

/-- Round-trip identity `castNoise₁ (uncastNoise₁ Z₁) = Z₁`. -/
@[simp] lemma castNoise₁_uncastNoise₁ (hp : PSCParams) {F : Type*} (Z₁ : ScFullNoise hp.spec₁ F) :
    castNoise₁ hp (uncastNoise₁ hp Z₁) = Z₁ := by
  ext j r c; rw [castNoise₁_apply]
  exact (uncastNoise₁_apply hp Z₁ j _ c).trans (by simp)

/-- Round-trip identity `castNoise₂ (uncastNoise₂ Z₂i) = Z₂i`. -/
@[simp] lemma castNoise₂_uncastNoise₂ (hp : PSCParams) {F : Type*} (Z₂i : ScFullNoise hp.spec₂ F) :
    castNoise₂ hp (uncastNoise₂ hp Z₂i) = Z₂i := by
  ext k r c; rw [castNoise₂_apply]
  exact (uncastNoise₂_apply hp Z₂i k _ c).trans (by simp)

private lemma uncastNoise₁_add (hp : PSCParams) {F : Type*} [Add F]
    (Z₁ Z₁' : ScFullNoise hp.spec₁ F) :
    uncastNoise₁ hp (Z₁ + Z₁') = uncastNoise₁ hp Z₁ + uncastNoise₁ hp Z₁' := rfl
private lemma uncastNoise₁_zero (hp : PSCParams) {F : Type*} [Zero F] :
    uncastNoise₁ hp (0 : ScFullNoise hp.spec₁ F) = 0 := rfl
private lemma uncastNoise₂_add (hp : PSCParams) {F : Type*} [Add F]
    (Z₂ Z₂' : ScFullNoise hp.spec₂ F) :
    uncastNoise₂ hp (Z₂ + Z₂') = uncastNoise₂ hp Z₂ + uncastNoise₂ hp Z₂' := rfl
private lemma uncastNoise₂_zero (hp : PSCParams) {F : Type*} [Zero F] :
    uncastNoise₂ hp (0 : ScFullNoise hp.spec₂ F) = 0 := rfl

/-- Rows at index `row.1 ≥ hp.β j` in `pscGen₁ hp W Z₁ j` are identically zero. -/
theorem pscGen₁_zero_rows (hp : PSCParams) {F : Type*} [Zero F] (W : Fin hp.canonicalL → F)
    (Z₁ : FullNoise₁ hp F) (j : Fin hp.G₁) {row : Fin hp.spec₁.R_rows} (hrow : hp.β j ≤ row.1)
    (col : Fin (hp.γ j)) : pscGen₁ hp W Z₁ j row col = 0 :=
  scGen_zero_rows hp.spec₁ W (castNoise₁ hp Z₁) j hrow col

/-- Rows at index `row.1 ≥ hp.β' k` in `pscGen₂ hp W Z₁ Z₂ i k` are identically zero. -/
theorem pscGen₂_zero_rows (hp : PSCParams) {F : Type*} [Zero F] (W : Fin hp.canonicalL → F)
    (Z₁ : FullNoise₁ hp F) (Z₂ : FullNoise₂ hp F) (i : Fin hp.P) (k : Fin hp.G₂)
    {row : Fin hp.spec₂.R_rows} (hrow : hp.β' k ≤ row.1) (col : Fin (hp.γ' k)) :
    pscGen₂ hp W Z₁ Z₂ i k row col = 0 :=
  scGen_zero_rows hp.spec₂ (reencodedMsg hp W Z₁ i) (castNoise₂ hp (Z₂ i)) k hrow col

/-- Combined tail-row vanishing for both `pscGen₁` and `pscGen₂`. -/
theorem pscGen_zero_rows (hp : PSCParams) {F : Type*} [Zero F] (W : Fin hp.canonicalL → F)
    (Z₁ : FullNoise₁ hp F) (Z₂ : FullNoise₂ hp F) :
    (∀ (j : Fin hp.G₁) (row : Fin hp.spec₁.R_rows) (col : Fin (hp.γ j)),
        hp.β j ≤ row.1 → pscGen₁ hp W Z₁ j row col = 0) ∧
      (∀ (i : Fin hp.P) (k : Fin hp.G₂) (row : Fin hp.spec₂.R_rows) (col : Fin (hp.γ' k)),
        hp.β' k ≤ row.1 → pscGen₂ hp W Z₁ Z₂ i k row col = 0) :=
  ⟨fun j _ col hrow ↦ pscGen₁_zero_rows hp W Z₁ j hrow col,
   fun i k _ col hrow ↦ pscGen₂_zero_rows hp W Z₁ Z₂ i k hrow col⟩

/-- Replicated row indices in the secondary staircase `spec₂` fit strictly inside
`Fin hp.spec₂.R_rows`. -/
lemma pscGen₂_row_bound (hp : PSCParams) (k : ℕ) (hk : k + 1 < hp.G₂) (r : Fin (k + 1)) :
    (hp.toRDCDSParams.R_r - hp.toRDCDSParams.S) + k - r.1 < hp.spec₂.R_rows :=
  hp.spec₂.hrep_bounds k hk r

/-- Injectivity of `W ↦ pscGen₁ hp W Z₁` for any fixed noise `Z₁`. -/
theorem pscGen₁_injective_left (hp : PSCParams) {F : Type*} [Zero F] (Z₁ : FullNoise₁ hp F) :
    Function.Injective (fun W : Fin hp.canonicalL → F ↦ pscGen₁ hp W Z₁) := by
  intro W₁ W₂ h
  have htop : reshapeMat hp.spec₁.hblock_zero (castMsg₁ hp W₁) =
      reshapeMat hp.spec₁.hblock_zero (castMsg₁ hp W₂) := by
    ext i col; rw [← scGen_top_zero hp.spec₁ (castMsg₁ hp W₁) (castNoise₁ hp Z₁) i col,
      ← scGen_top_zero hp.spec₁ (castMsg₁ hp W₂) (castNoise₁ hp Z₁) i col]
    exact congrFun (congrFun (congrFun h ⟨0, hp.G₁_pos⟩) _) col
  have hflat := congrArg (flattenMat hp.spec₁.hblock_zero) htop
  rw [flattenMat_reshapeMat, flattenMat_reshapeMat] at hflat; exact hflat

/-- Injectivity of `W ↦ C₁(Avail, :) * pscGen₁ hp W Z₁` in read Case 1. -/
theorem pscGen₁_injective_of_decode (hp : PSCParams) {B : ℕ} {F : Type*} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (D : Finset (Fin hp.toRDCDSParams.N))
    (hD : D.card + hp.toRDCDSParams.omega + hp.toRDCDSParams.K_c ≤ hp.toRDCDSParams.N)
    (Z₁ : FullNoise₁ hp F) :
    Function.Injective (fun W : Fin hp.canonicalL → F ↦ fun j : Fin hp.G₁ ↦
      ((pscC₁ hp cn hB).submatrix ((Finset.univ \ D).orderEmbOfFin rfl) id) *
        pscGen₁ hp W Z₁ j) := by
  obtain ⟨hJ, dec, hdec⟩ := pscGen_decode_case1 hp cn hB D hD
  intro W₁ W₂ h
  have heq : (fun j : Fin (hp.α₁ - (hp.toRDCDSParams.N - hp.toRDCDSParams.omega) + D.card + 1) ↦
      ((pscC₁ hp cn hB).submatrix ((Finset.univ \ D).orderEmbOfFin rfl) id) *
        pscGen₁ hp W₁ Z₁ ⟨j.1, j.2.trans_le hJ⟩) =
      (fun (j : Fin _) ↦ ((pscC₁ hp cn hB).submatrix ((Finset.univ \ D).orderEmbOfFin rfl) id) *
        pscGen₁ hp W₂ Z₁ ⟨j.1, j.2.trans_le hJ⟩) := by
    ext j r c; exact congrFun (congrFun (congrFun h ⟨j.1, j.2.trans_le hJ⟩) r) c
  dsimp [pscC₁] at heq; rw [← hdec W₁ Z₁, ← hdec W₂ Z₁, heq]

/-- Primary storage vector `C₁(n, :) * M₁` at server `n`. -/
def pscStor₁ (hp : PSCParams) {B : ℕ} {F : Type*} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (W : Fin hp.canonicalL → F) (Z₁ : FullNoise₁ hp F)
    (n : Fin hp.toRDCDSParams.N) : ∀ j : Fin hp.G₁, Fin (hp.γ j) → F :=
  fun j col ↦ (pscC₁ hp cn hB * pscGen₁ hp W Z₁ j) n col

/-- Secondary re-encoded storage vector `C₂(n, :) * M₂` at an unconstrained server `n`. -/
def pscStor₂ (hp : PSCParams) {B : ℕ} {F : Type*} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (W : Fin hp.canonicalL → F) (Z₁ : FullNoise₁ hp F) (Z₂ : FullNoise₂ hp F)
    (n : Fin hp.toRDCDSParams.N) : Fin hp.P → ∀ k : Fin hp.G₂, Fin (hp.γ' k) → F :=
  fun i k col ↦ (pscC₂ hp cn hB * pscGen₂ hp W Z₁ Z₂ i k) n col

/-- Definitional unfolding of `pscStor₁`. -/
lemma pscStor₁_def (hp : PSCParams) {B : ℕ} {F : Type*} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (W : Fin hp.canonicalL → F) (Z₁ : FullNoise₁ hp F)
    (n : Fin hp.toRDCDSParams.N) :
    pscStor₁ hp cn hB W Z₁ n = fun j col ↦ (pscC₁ hp cn hB * pscGen₁ hp W Z₁ j) n col := rfl

/-- Definitional unfolding of `pscStor₂`. -/
lemma pscStor₂_def (hp : PSCParams) {B : ℕ} {F : Type*} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (W : Fin hp.canonicalL → F) (Z₁ : FullNoise₁ hp F) (Z₂ : FullNoise₂ hp F)
    (n : Fin hp.toRDCDSParams.N) :
    pscStor₂ hp cn hB W Z₁ Z₂ n =
      fun i k col ↦ (pscC₂ hp cn hB * pscGen₂ hp W Z₁ Z₂ i k) n col := rfl

/-- Additivity of `pscStor₁`. -/
theorem pscStor₁_add (hp : PSCParams) {B : ℕ} {F : Type*} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (W₁ W₂ : Fin hp.canonicalL → F) (Z₁ Z₁' : FullNoise₁ hp F)
    (n : Fin hp.toRDCDSParams.N) :
    pscStor₁ hp cn hB (W₁ + W₂) (Z₁ + Z₁') n =
      pscStor₁ hp cn hB W₁ Z₁ n + pscStor₁ hp cn hB W₂ Z₁' n := by
  ext j col; dsimp [pscStor₁]; rw [pscGen₁_add]
  change (pscC₁ hp cn hB * (pscGen₁ hp W₁ Z₁ j + pscGen₁ hp W₂ Z₁' j)) n col = _
  rw [Matrix.mul_add]; rfl

/-- Additivity of `pscStor₂`. -/
theorem pscStor₂_add (hp : PSCParams) {B : ℕ} {F : Type*} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (W₁ W₂ : Fin hp.canonicalL → F) (Z₁ Z₁' : FullNoise₁ hp F) (Z₂ Z₂' : FullNoise₂ hp F)
    (n : Fin hp.toRDCDSParams.N) :
    pscStor₂ hp cn hB (W₁ + W₂) (Z₁ + Z₁') (Z₂ + Z₂') n =
      pscStor₂ hp cn hB W₁ Z₁ Z₂ n + pscStor₂ hp cn hB W₂ Z₁' Z₂' n := by
  ext i k col; dsimp [pscStor₂]; rw [pscGen₂_add]
  change (pscC₂ hp cn hB * (pscGen₂ hp W₁ Z₁ Z₂ i k + pscGen₂ hp W₂ Z₁' Z₂' i k)) n col = _
  rw [Matrix.mul_add]; rfl

/-- Universal $R_r$-recoverability for `PSCParams`: for any subset `ℛ` of at least `R_r` servers,
there exists a deterministic decoder recovering `W` from the storage symbols of servers in `ℛ`. -/
theorem pscGen_recover_of_card_ge (hp : PSCParams) {B : ℕ} {F : Type*} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (ℛ : Finset (Fin hp.toRDCDSParams.N)) (hℛ : hp.toRDCDSParams.R_r ≤ ℛ.card) :
    ∃ dec : (∀ _ : ℛ, ∀ j : Fin hp.G₁, Fin (hp.γ j) → F) →
      (∀ _ : { n : ℛ // hp.toRDCDSParams.S ≤ n.1.1 },
        Fin hp.P → ∀ k : Fin hp.G₂, Fin (hp.γ' k) → F) → Fin hp.canonicalL → F,
      ∀ (W : Fin hp.canonicalL → F) (Z₁ : FullNoise₁ hp F) (Z₂ : FullNoise₂ hp F),
        dec (fun n ↦ pscStor₁ hp cn hB W Z₁ n.1) (fun n ↦ pscStor₂ hp cn hB W Z₁ Z₂ n.1.1) = W := by
  let D := Finset.univ \ ℛ
  have hAvail : Finset.univ \ D = ℛ := Finset.sdiff_sdiff_eq_self (Finset.subset_univ ℛ)
  have hD_le : D.card ≤ hp.toRDCDSParams.N - hp.toRDCDSParams.R_r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ ℛ), Finset.card_univ, Fintype.card_fin]
    have : ℛ.card ≤ hp.toRDCDSParams.N := by simpa using Finset.card_le_univ ℛ
    omega
  let toY₁ : (∀ _ : ℛ, ∀ j : Fin hp.G₁, Fin (hp.γ j) → F) →
      ∀ j : Fin hp.G₁, Matrix (Fin (Finset.univ \ D).card) (Fin (hp.γ j)) F := fun s₁ j ↦
    Matrix.of fun r col ↦ s₁ ⟨(Finset.univ \ D).orderEmbOfFin rfl r,
      hAvail ▸ Finset.orderEmbOfFin_mem (Finset.univ \ D) rfl r⟩ j col
  have htoY₁ : ∀ W Z₁, toY₁ (fun n ↦ pscStor₁ hp cn hB W Z₁ n.1) = fun j ↦
      ((pscC₁ hp cn hB).submatrix ((Finset.univ \ D).orderEmbOfFin rfl) id) *
        pscGen₁ hp W Z₁ j := fun W Z₁ ↦ by
    ext j r col; dsimp [toY₁, pscStor₁, pscC₁]; rw [Matrix.mul_apply, Matrix.mul_apply]; rfl
  by_cases hCase : D.card + hp.toRDCDSParams.omega + hp.toRDCDSParams.K_c ≤ hp.toRDCDSParams.N
  · obtain ⟨hJ, dec₁, hdec₁⟩ := pscGen_decode_case1 hp cn hB D hCase
    refine ⟨fun s₁ _ ↦ dec₁ (fun j ↦ toY₁ s₁ ⟨j.1, j.2.trans_le hJ⟩), fun W Z₁ _ ↦ ?_⟩
    dsimp only; rw [htoY₁]; exact hdec₁ W Z₁
  · push Not at hCase
    obtain ⟨hJ₁, hJ₂, dec₂, hdec₂⟩ := pscGen_decode_case2 hp cn hB D hCase hD_le
    let Avail₁ := (Finset.univ.filter fun n : Fin hp.toRDCDSParams.N ↦ hp.toRDCDSParams.S ≤ n.1) \ D
    let D₁ := D.filter fun n : Fin hp.toRDCDSParams.N ↦ hp.toRDCDSParams.S ≤ n.1
    let J₁ := D.card + hp.toRDCDSParams.omega + hp.toRDCDSParams.K_c - hp.toRDCDSParams.N
    let J₂ := hp.α'₁ - (hp.toRDCDSParams.N - hp.toRDCDSParams.S - hp.toRDCDSParams.omega) +
      D₁.card + 1
    let toY₂ : (∀ _ : { n : ℛ // hp.toRDCDSParams.S ≤ n.1.1 },
        Fin hp.P → ∀ k : Fin hp.G₂, Fin (hp.γ' k) → F) →
        Fin J₁ → ∀ k : Fin J₂, Matrix (Fin Avail₁.card) (Fin (hp.γ' ⟨k.1, k.2.trans_le hJ₂⟩)) F :=
      fun s₂ (i : Fin J₁) (k : Fin J₂) ↦ Matrix.of fun r col ↦
        let n := Avail₁.orderEmbOfFin rfl r
        have hn_mem : n ∈ Avail₁ := Finset.orderEmbOfFin_mem Avail₁ rfl r
        s₂ ⟨⟨n, hAvail ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ n, (Finset.mem_sdiff.mp hn_mem).2⟩⟩,
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hn_mem).1).2⟩
          ⟨i.1, i.2.trans_le hJ₁⟩ ⟨k.1, k.2.trans_le hJ₂⟩ col
    refine ⟨fun s₁ s₂ ↦ dec₂ (toY₁ s₁) (toY₂ s₂), fun W Z₁ Z₂ ↦ ?_⟩
    have htoY₂ : toY₂ (fun n ↦ pscStor₂ hp cn hB W Z₁ Z₂ n.1.1) =
        fun (i : Fin J₁) (k : Fin J₂) ↦
          ((pscC₂ hp cn hB).submatrix (Avail₁.orderEmbOfFin rfl) id) *
            pscGen₂ hp W Z₁ Z₂ ⟨i.1, i.2.trans_le hJ₁⟩ ⟨k.1, k.2.trans_le hJ₂⟩ := by
      ext i k r col; dsimp [toY₂, pscStor₂, pscC₂]; rw [Matrix.mul_apply, Matrix.mul_apply]; rfl
    dsimp only; rw [htoY₁, htoY₂]; exact hdec₂ W Z₁ Z₂

/-- Storage vector `C(n, :) * M` at server `n` in the homogeneous scheme. -/
def homStor (hp : HomParams) {B : ℕ} {F : Type*} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.specHom.R_rows ≤ B)
    (W : Fin hp.canonicalL → F) (Z : ScFullNoise hp.specHom F)
    (n : Fin hp.toRDCDSParams.N) : ∀ j : Fin hp.G₁, Fin (hp.γ j) → F :=
  fun j col ↦ (homC hp cn hB * scGen hp.specHom W Z j) n col

/-- Definitional unfolding of `homStor`. -/
lemma homStor_def (hp : HomParams) {B : ℕ} {F : Type*} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.specHom.R_rows ≤ B)
    (W : Fin hp.canonicalL → F) (Z : ScFullNoise hp.specHom F)
    (n : Fin hp.toRDCDSParams.N) :
    homStor hp cn hB W Z n = fun j col ↦ (homC hp cn hB * scGen hp.specHom W Z j) n col := rfl

/-- Additivity of `homStor`. -/
theorem homStor_add (hp : HomParams) {B : ℕ} {F : Type*} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.specHom.R_rows ≤ B)
    (W₁ W₂ : Fin hp.canonicalL → F) (Z₁ Z₂ : ScFullNoise hp.specHom F)
    (n : Fin hp.toRDCDSParams.N) :
    homStor hp cn hB (W₁ + W₂) (Z₁ + Z₂) n =
      homStor hp cn hB W₁ Z₁ n + homStor hp cn hB W₂ Z₂ n := by
  ext j col; dsimp [homStor]
  let j' : Fin hp.specHom.G := j
  let W₁' : Fin hp.specHom.L_msg → F := W₁; let W₂' : Fin hp.specHom.L_msg → F := W₂
  change (homC hp cn hB * scGen hp.specHom (W₁' + W₂') (Z₁ + Z₂) j') n col = _
  rw [scGen_add, Matrix.mul_add]; rfl

/-- Universal $R_r$-recoverability for `HomParams`: for any subset `ℛ` of at least `R_r` servers,
there exists a deterministic decoder recovering `W` from the storage symbols of servers in `ℛ`. -/
theorem hom_recover_of_card_ge (hp : HomParams) {B : ℕ} {F : Type*} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.specHom.R_rows ≤ B)
    (ℛ : Finset (Fin hp.toRDCDSParams.N)) (hℛ : hp.toRDCDSParams.R_r ≤ ℛ.card) :
    ∃ dec : (∀ _ : ℛ, ∀ j : Fin hp.G₁, Fin (hp.γ j) → F) → Fin hp.canonicalL → F,
      ∀ (W : Fin hp.canonicalL → F) (Z : ScFullNoise hp.specHom F),
        dec (fun n ↦ homStor hp cn hB W Z n.1) = W := by
  let D := Finset.univ \ ℛ
  have hAvail : Finset.univ \ D = ℛ := Finset.sdiff_sdiff_eq_self (Finset.subset_univ ℛ)
  have hD_le : D.card ≤ hp.toRDCDSParams.N - hp.toRDCDSParams.R_r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ ℛ), Finset.card_univ, Fintype.card_fin]
    have : ℛ.card ≤ hp.toRDCDSParams.N := by simpa using Finset.card_le_univ ℛ
    omega
  obtain ⟨hJ, dec, hdec⟩ := hom_decode hp cn hB D hD_le
  refine ⟨fun s ↦ dec (fun j ↦ Matrix.of fun r col ↦
    s ⟨(Finset.univ \ D).orderEmbOfFin rfl r,
      hAvail ▸ Finset.orderEmbOfFin_mem (Finset.univ \ D) rfl r⟩
      ⟨j.1, j.2.trans_le hJ⟩ col), fun W Z ↦ ?_⟩
  have hY : (fun (j : Fin (hp.α₁ - (hp.toRDCDSParams.N - hp.toRDCDSParams.omega) + D.card + 1)) ↦
      Matrix.of fun r col ↦ homStor hp cn hB W Z ((Finset.univ \ D).orderEmbOfFin rfl r)
        ⟨j.1, j.2.trans_le hJ⟩ col) =
      (fun (j : Fin _) ↦ ((homC hp cn hB).submatrix ((Finset.univ \ D).orderEmbOfFin rfl) id) *
        scGen hp.specHom W Z ⟨j.1, j.2.trans_le hJ⟩) := by
    ext j r col; let j' : Fin hp.specHom.G := ⟨j.1, j.2.trans_le hJ⟩
    let W' : Fin hp.specHom.L_msg → F := W; let col' : Fin (hp.specHom.γ j') := col
    change (homC hp cn hB * scGen hp.specHom W' Z j')
      ((Finset.univ \ D).orderEmbOfFin rfl r) col' =
      ((homC hp cn hB).submatrix ((Finset.univ \ D).orderEmbOfFin rfl) id *
        scGen hp.specHom W' Z j') r col'
    rw [Matrix.mul_apply, Matrix.mul_apply]; rfl
  dsimp only; rw [hY]; exact hdec W Z

/-! #### 1. Partially Storage-Constrained Update Case 1 (`D.card + X + K_c ≤ R_r`) -/

/-- Number of active primary blocks `G₁_act = α₁ - (R_r - |D| - X) + 1` in update Case 1. -/
def pscCase1G₁ (hp : PSCParams) (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ) : ℕ :=
  hp.α₁ - (hp.toRDCDSParams.R_r - D.card - X) + 1

/-- Positivity `0 < pscCase1G₁ hp D X`. -/
lemma pscCase1G₁_pos (hp : PSCParams) (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ) :
    0 < pscCase1G₁ hp D X := Nat.succ_pos _

/-- In update Case 1, `D.card + X ≤ hp.toRDCDSParams.omega`. -/
lemma pscCase1_DX_le_omega (hp : PSCParams) {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ}
    (hCase1 : D.card + X + hp.toRDCDSParams.K_c ≤ hp.toRDCDSParams.R_r) :
    D.card + X ≤ hp.toRDCDSParams.omega := by have := hp.omega_eq; have := hp.hSKc; omega

/-- Active Case 1 block count bound `pscCase1G₁ hp D X ≤ hp.G₁`. -/
lemma pscCase1G₁_le (hp : PSCParams) {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ}
    (hCase1 : D.card + X + hp.toRDCDSParams.K_c ≤ hp.toRDCDSParams.R_r) :
    pscCase1G₁ hp D X ≤ hp.G₁ := by
  have := hp.Rr_le_α₁; rw [hp.G₁_def]; dsimp [pscCase1G₁]; omega

/-- Active Case 1 block count bound `pscCase1G₁ hp D X ≤ hp.spec₁.G`. -/
lemma pscCase1G₁_le_spec₁ (hp : PSCParams) {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ}
    (hCase1 : D.card + X + hp.toRDCDSParams.K_c ≤ hp.toRDCDSParams.R_r) :
    pscCase1G₁ hp D X ≤ hp.spec₁.G := (pscCase1G₁_le hp hCase1).trans hp.spec₁_G.symm.le

/-- Active Case 1 `X`-row security noise family type. -/
abbrev Case1SecNoise (hp : PSCParams) (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ)
    (hCase1 : D.card + X + hp.toRDCDSParams.K_c ≤ hp.toRDCDSParams.R_r) (F : Type*) :=
  ∀ j : Fin (pscCase1G₁ hp D X),
    Matrix (Fin X) (Fin (hp.γ ⟨j.1, j.2.trans_le (pscCase1G₁_le hp hCase1)⟩)) F

/-- Definitional security-noise cast for active Case 1 blocks. -/
def castSecNoiseCase1 (hp : PSCParams) {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ}
    (hCase1 : D.card + X + hp.toRDCDSParams.K_c ≤ hp.toRDCDSParams.R_r) {F : Type*}
    (Z₁_sec : Case1SecNoise hp D X hCase1 F) :
    ScSecNoise hp.spec₁ X (pscCase1G₁ hp D X) (pscCase1G₁_le_spec₁ hp hCase1) F := Z₁_sec

/-- Row-threshold truncation bound for active Case 1 blocks in `hp.spec₁`. -/
lemma pscCase1_bound (hp : PSCParams) {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ}
    (hCase1 : D.card + X + hp.toRDCDSParams.K_c ≤ hp.toRDCDSParams.R_r) :
    hp.spec₁.α ⟨0, hp.spec₁.hG_pos⟩ + X + D.card ≤
      hp.spec₁.R_thresh + (pscCase1G₁ hp D X - 1) := by
  have := hp.Rr_le_α₁; rw [hp.spec₁_α_zero, hp.spec₁_R_thresh]; dsimp [pscCase1G₁]; omega

private lemma pscCase1_last_α (hp : PSCParams) {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ}
    (hCase1 : D.card + X + hp.toRDCDSParams.K_c ≤ hp.toRDCDSParams.R_r) :
    hp.α ⟨pscCase1G₁ hp D X - 1,
      by have := pscCase1G₁_pos hp D X; have := pscCase1G₁_le hp hCase1; omega⟩ =
      hp.toRDCDSParams.R_r - D.card - X := by
  have := hp.Rr_le_α₁; rw [hp.α_def]; dsimp [pscCase1G₁]; omega

/-- Exact column-count sum for the active primary blocks in update Case 1. -/
theorem pscCase1_sum_γ (hp : PSCParams) {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ}
    (hCase1 : D.card + X + hp.toRDCDSParams.K_c ≤ hp.toRDCDSParams.R_r) :
    ∑ j : Fin (pscCase1G₁ hp D X), hp.γ ⟨j.1, j.2.trans_le (pscCase1G₁_le hp hCase1)⟩ =
      hp.canonicalL / (hp.toRDCDSParams.R_r - D.card - X) := by
  let last : Fin hp.G₁ := ⟨pscCase1G₁ hp D X - 1,
    by have := pscCase1G₁_pos hp D X; have := pscCase1G₁_le hp hCase1; omega⟩
  have hsum : ∑ j : Fin (pscCase1G₁ hp D X), hp.γ ⟨j.1, j.2.trans_le (pscCase1G₁_le hp hCase1)⟩ =
      ∑ r : Fin (last.1 + 1), hp.γ ⟨r.1, by omega⟩ :=
    Fintype.sum_equiv (finCongr (by dsimp [last]; have := pscCase1G₁_pos hp D X; omega))
      _ _ (fun _ ↦ rfl)
  rw [hsum, hp.sum_γ_eq_lam last, hp.lam_def, pscCase1_last_α hp hCase1]

/-- Divisibility `(R_r - |D| - X) ∣ L` in update Case 1. -/
theorem pscCase1_dvd_canonicalL (hp : PSCParams) {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ}
    (hCase1 : D.card + X + hp.toRDCDSParams.K_c ≤ hp.toRDCDSParams.R_r) :
    (hp.toRDCDSParams.R_r - D.card - X) ∣ hp.canonicalL := by
  rw [← pscCase1_last_α hp hCase1]; exact hp.α_dvd_canonicalL _

section PSCCase1

variable (hp : PSCParams) {B : ℕ} {F : Type*} [Field F]
  (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
  (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ)
  (hCase1 : D.card + X + hp.toRDCDSParams.K_c ≤ hp.toRDCDSParams.R_r)

/-- Zero-forcing update noise pair `(Z₁_full, 0)` for `PSCParams` Case 1. -/
noncomputable def pscUpdateCase1Noise (Δ : Fin hp.canonicalL → F)
    (Z₁_sec : Case1SecNoise hp D X hCase1 F) : FullNoise₁ hp F × FullNoise₂ hp F :=
  (uncastNoise₁ hp (scUpdateNoise hp.spec₁ hp.toRDCDSParams.omega hp.spec₁_β
    (pscC₁ hp cn hB) D X (pscCase1_DX_le_omega hp hCase1) (pscCase1G₁ hp D X)
    (pscCase1G₁_le_spec₁ hp hCase1) (castMsg₁ hp Δ) (castSecNoiseCase1 hp hCase1 Z₁_sec)), 0)

/-- Definitional unfolding of `pscUpdateCase1Noise`. -/
lemma pscUpdateCase1Noise_def (Δ : Fin hp.canonicalL → F)
    (Z₁_sec : Case1SecNoise hp D X hCase1 F) :
    pscUpdateCase1Noise hp cn hB D X hCase1 Δ Z₁_sec =
      (uncastNoise₁ hp (scUpdateNoise hp.spec₁ hp.toRDCDSParams.omega hp.spec₁_β
        (pscC₁ hp cn hB) D X (pscCase1_DX_le_omega hp hCase1) (pscCase1G₁ hp D X)
        (pscCase1G₁_le_spec₁ hp hCase1) (castMsg₁ hp Δ)
        (castSecNoiseCase1 hp hCase1 Z₁_sec)), 0) := rfl

private lemma pscUpdateCase1Noise_fst (Δ : Fin hp.canonicalL → F)
    (Z₁_sec : Case1SecNoise hp D X hCase1 F) :
    (pscUpdateCase1Noise hp cn hB D X hCase1 Δ Z₁_sec).1 =
      uncastNoise₁ hp (scUpdateNoise hp.spec₁ hp.toRDCDSParams.omega hp.spec₁_β
        (pscC₁ hp cn hB) D X (pscCase1_DX_le_omega hp hCase1) (pscCase1G₁ hp D X)
        (pscCase1G₁_le_spec₁ hp hCase1) (castMsg₁ hp Δ) (castSecNoiseCase1 hp hCase1 Z₁_sec)) := rfl

/-- The secondary noise component of `pscUpdateCase1Noise` is identically zero. -/
@[simp] lemma pscUpdateCase1Noise_snd (Δ : Fin hp.canonicalL → F)
    (Z₁_sec : Case1SecNoise hp D X hCase1 F) :
    (pscUpdateCase1Noise hp cn hB D X hCase1 Δ Z₁_sec).2 = 0 := rfl

/-- Additivity of `pscUpdateCase1Noise`. -/
theorem pscUpdateCase1Noise_add (Δ₁ Δ₂ : Fin hp.canonicalL → F)
    (Z₁ Z₁' : Case1SecNoise hp D X hCase1 F) :
    pscUpdateCase1Noise hp cn hB D X hCase1 (Δ₁ + Δ₂) (Z₁ + Z₁') =
      pscUpdateCase1Noise hp cn hB D X hCase1 Δ₁ Z₁ +
        pscUpdateCase1Noise hp cn hB D X hCase1 Δ₂ Z₁' := by
  refine Prod.ext ?_ (add_zero 0).symm
  rw [Prod.fst_add, pscUpdateCase1Noise_fst, pscUpdateCase1Noise_fst, pscUpdateCase1Noise_fst]
  have hW : castMsg₁ hp (Δ₁ + Δ₂) = castMsg₁ hp Δ₁ + castMsg₁ hp Δ₂ := rfl
  have hZ : castSecNoiseCase1 hp hCase1 (Z₁ + Z₁') =
      castSecNoiseCase1 hp hCase1 Z₁ + castSecNoiseCase1 hp hCase1 Z₁' := rfl
  rw [hW, hZ, scUpdateNoise_add, uncastNoise₁_add]

/-- `pscUpdateCase1Noise` maps zero inputs `(0, 0)` to `(0, 0)`. -/
theorem pscUpdateCase1Noise_zero :
    pscUpdateCase1Noise hp cn hB D X hCase1 (0 : Fin hp.canonicalL → F) 0 = 0 := by
  refine Prod.ext ?_ rfl
  rw [Prod.fst_zero, pscUpdateCase1Noise_fst]
  have hW : castMsg₁ hp (0 : Fin hp.canonicalL → F) = 0 := rfl
  have hZ : castSecNoiseCase1 hp hCase1 (0 : Case1SecNoise hp D X hCase1 F) = 0 := rfl
  rw [hW, hZ, scUpdateNoise_zero, uncastNoise₁_zero]

/-- In update Case 1, blocks `j ≥ G₁_act` of `pscGen₁` vanish identically. -/
theorem pscGen₁_pscUpdateCase1Noise_zero_of_ge (Δ : Fin hp.canonicalL → F)
    (Z₁_sec : Case1SecNoise hp D X hCase1 F) (j : Fin hp.G₁) (hj : pscCase1G₁ hp D X ≤ j.1) :
    pscGen₁ hp Δ (pscUpdateCase1Noise hp cn hB D X hCase1 Δ Z₁_sec).1 j = 0 := by
  rw [pscGen₁_def, pscUpdateCase1Noise_fst, castNoise₁_uncastNoise₁]
  exact scGen_scUpdateNoise_zero_of_ge hp.spec₁ hp.toRDCDSParams.omega hp.spec₁_β
    (pscC₁ hp cn hB) D X (pscCase1_DX_le_omega hp hCase1) (pscCase1G₁ hp D X)
    (pscCase1G₁_le_spec₁ hp hCase1) (pscCase1G₁_pos hp D X) hp.spec₁_α_step
    (pscCase1_bound hp hCase1) (castMsg₁ hp Δ) (castSecNoiseCase1 hp hCase1 Z₁_sec) j hj

/-- In update Case 1, all re-encoded message vectors `reencodedMsg` vanish identically. -/
theorem reencodedMsg_pscUpdateCase1Noise_eq_zero (Δ : Fin hp.canonicalL → F)
    (Z₁_sec : Case1SecNoise hp D X hCase1 F) (i : Fin hp.P) :
    reencodedMsg hp Δ (pscUpdateCase1Noise hp cn hB D X hCase1 Δ Z₁_sec).1 i = 0 := by
  ext idx; rw [reencodedMsg_def]
  have hvec : (fun r : Fin hp.G₁ ↦ fun col ↦
      pscGen₁ hp Δ (pscUpdateCase1Noise hp cn hB D X hCase1 Δ Z₁_sec).1 r
        ⟨hp.toRDCDSParams.R_r + hp.G₁ - 1 - r.1 + i.1, pscGen₁_row_bound hp r i⟩ col) = 0 := by
    ext r col; by_cases hr : pscCase1G₁ hp D X ≤ r.1
    · rw [pscGen₁_pscUpdateCase1Noise_zero_of_ge hp cn hB D X hCase1 Δ Z₁_sec r hr]; rfl
    · push Not at hr; rw [pscGen₁_def, pscUpdateCase1Noise_fst, castNoise₁_uncastNoise₁]
      have hKc_le := hp.Kc_le_α₁; have hRr := hp.Rr_le_α₁; have hG₁ := hp.G₁_def
      have hrow_ge : hp.spec₁.α r + X + D.card ≤
          hp.toRDCDSParams.R_r + hp.G₁ - 1 - r.1 + i.1 := by
        rw [hp.spec₁_α, hp.α_def]; dsimp [pscCase1G₁] at hr ⊢; omega
      exact scGen_scUpdateNoise_zero_rows_of_lt hp.spec₁ hp.toRDCDSParams.omega hp.spec₁_β
        (pscC₁ hp cn hB) D X (pscCase1_DX_le_omega hp hCase1) (pscCase1G₁ hp D X)
        (pscCase1G₁_le_spec₁ hp hCase1) (castMsg₁ hp Δ)
        (castSecNoiseCase1 hp hCase1 Z₁_sec) r hr hrow_ge col
  rw [hvec, concatVec_zero]; rfl

/-- In update Case 1, the entire secondary matrix `pscGen₂` vanishes identically. -/
theorem pscGen₂_pscUpdateCase1Noise_eq_zero (Δ : Fin hp.canonicalL → F)
    (Z₁_sec : Case1SecNoise hp D X hCase1 F) :
    pscGen₂ hp Δ (pscUpdateCase1Noise hp cn hB D X hCase1 Δ Z₁_sec).1
      (pscUpdateCase1Noise hp cn hB D X hCase1 Δ Z₁_sec).2 = 0 := by
  ext i k row col; rw [pscGen₂_def]
  have hW : reencodedMsg hp Δ (pscUpdateCase1Noise hp cn hB D X hCase1 Δ Z₁_sec).1 i =
      (0 : Fin hp.spec₂.L_msg → F) :=
    reencodedMsg_pscUpdateCase1Noise_eq_zero hp cn hB D X hCase1 Δ Z₁_sec i
  have hZ := castNoise₂_zero_of_eq hp _
    (congrFun (pscUpdateCase1Noise_snd hp cn hB D X hCase1 Δ Z₁_sec) i)
  let k' : Fin hp.spec₂.G := k; change scGen hp.spec₂ _ _ k' row col = 0
  rw [hW, hZ, scGen_zero]; rfl

/-- In update Case 1, dropout servers `n ∈ D` observe `0` in `M₁`. -/
theorem pscGen₁_pscUpdateCase1Noise_drop_zero (Δ : Fin hp.canonicalL → F)
    (Z₁_sec : Case1SecNoise hp D X hCase1 F) (j : Fin hp.G₁)
    {n : Fin hp.toRDCDSParams.N} (hn : n ∈ D) :
    (pscC₁ hp cn hB *
      pscGen₁ hp Δ (pscUpdateCase1Noise hp cn hB D X hCase1 Δ Z₁_sec).1 j) n = 0 := by
  rw [pscGen₁_def, pscUpdateCase1Noise_fst, castNoise₁_uncastNoise₁]
  exact scGen_scUpdateNoise_drop_zero hp.spec₁ hp.toRDCDSParams.omega hp.spec₁_β
    (pscC₁ hp cn hB) D X (pscCase1_DX_le_omega hp hCase1) (pscCase1G₁ hp D X)
    (pscCase1G₁_le_spec₁ hp hCase1) (fun hr hc ↦ isUnit_cauchyC_castLE_submatrix cn hB hr hc)
    (pscCase1G₁_pos hp D X) hp.spec₁_α_step (pscCase1_bound hp hCase1)
    (castMsg₁ hp Δ) (castSecNoiseCase1 hp hCase1 Z₁_sec) j hn

/-- In update Case 1, every server observes `0` in `M₂`. -/
theorem pscGen₂_pscUpdateCase1Noise_drop_zero (Δ : Fin hp.canonicalL → F)
    (Z₁_sec : Case1SecNoise hp D X hCase1 F)
    (i : Fin hp.P) (k : Fin hp.G₂) (n : Fin hp.toRDCDSParams.N) :
    (pscC₂ hp cn hB *
      pscGen₂ hp Δ (pscUpdateCase1Noise hp cn hB D X hCase1 Δ Z₁_sec).1
        (pscUpdateCase1Noise hp cn hB D X hCase1 Δ Z₁_sec).2 i k) n = 0 := by
  have h0 : pscGen₂ hp Δ (pscUpdateCase1Noise hp cn hB D X hCase1 Δ Z₁_sec).1
      (pscUpdateCase1Noise hp cn hB D X hCase1 Δ Z₁_sec).2 i k = 0 :=
    congrFun (congrFun (pscGen₂_pscUpdateCase1Noise_eq_zero hp cn hB D X hCase1 Δ Z₁_sec) i) k
  rw [h0, Matrix.mul_zero]; rfl

/-- Bijectivity of `Z₁_sec ↦ Q₁(𝒳)` in update Case 1 for any fixed `Δ` and `X`-subset `𝒳`
disjoint from `D`. -/
theorem pscGen₁_pscUpdateCase1Noise_sec_bijective
    (𝒳 : Finset (Fin hp.toRDCDSParams.N)) (hdisj : Disjoint 𝒳 D) (h𝒳 : 𝒳.card = X)
    (Δ : Fin hp.canonicalL → F) :
    Function.Bijective
      (fun Z₁_sec : Case1SecNoise hp D X hCase1 F ↦ fun j : Fin (pscCase1G₁ hp D X) ↦
        ((pscC₁ hp cn hB).submatrix (𝒳.orderEmbOfFin h𝒳) id) *
          pscGen₁ hp Δ (pscUpdateCase1Noise hp cn hB D X hCase1 Δ Z₁_sec).1
            ⟨j.1, j.2.trans_le (pscCase1G₁_le hp hCase1)⟩) := by
  have heq :
      (fun Z₁_sec : Case1SecNoise hp D X hCase1 F ↦ fun j : Fin (pscCase1G₁ hp D X) ↦
        ((pscC₁ hp cn hB).submatrix (𝒳.orderEmbOfFin h𝒳) id) *
          pscGen₁ hp Δ (pscUpdateCase1Noise hp cn hB D X hCase1 Δ Z₁_sec).1
            ⟨j.1, j.2.trans_le (pscCase1G₁_le hp hCase1)⟩) =
      (fun Z₁_sec ↦ fun j : Fin (pscCase1G₁ hp D X) ↦
        ((pscC₁ hp cn hB).submatrix (𝒳.orderEmbOfFin h𝒳) id) *
          scGen hp.spec₁ (castMsg₁ hp Δ) (scUpdateNoise hp.spec₁ hp.toRDCDSParams.omega
            hp.spec₁_β (pscC₁ hp cn hB) D X (pscCase1_DX_le_omega hp hCase1)
            (pscCase1G₁ hp D X) (pscCase1G₁_le_spec₁ hp hCase1)
            (castMsg₁ hp Δ) (castSecNoiseCase1 hp hCase1 Z₁_sec))
            ⟨j.1, j.2.trans_le (pscCase1G₁_le_spec₁ hp hCase1)⟩) := by
    ext Z₁_sec j r col
    rw [pscGen₁_def, pscUpdateCase1Noise_fst, castNoise₁_uncastNoise₁]; rfl
  rw [heq]
  exact scGen_scUpdateNoise_sec_bijective hp.spec₁ hp.toRDCDSParams.omega hp.spec₁_β
    (pscC₁ hp cn hB) D X (pscCase1_DX_le_omega hp hCase1) (pscCase1G₁ hp D X)
    (pscCase1G₁_le_spec₁ hp hCase1) (fun hr hc ↦ isUnit_cauchyC_castLE_submatrix cn hB hr hc)
    𝒳 hdisj h𝒳 (castMsg₁ hp Δ)

end PSCCase1

/-! #### 2. Partially Storage-Constrained Update Case 2 (`R_r < D.card + X + K_c`) -/

/-- Number of active re-encoded sub-matrices `P_act = |D| + X + K_c - R_r` in update Case 2. -/
def pscCase2P (hp : PSCParams) (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ) : ℕ :=
  D.card + X + hp.toRDCDSParams.K_c - hp.toRDCDSParams.R_r

/-- Definitional unfolding of `pscCase2P`. -/
lemma pscCase2P_def (hp : PSCParams) (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ) :
    pscCase2P hp D X = D.card + X + hp.toRDCDSParams.K_c - hp.toRDCDSParams.R_r := rfl

/-- Number of active secondary blocks `G₂_act = α'₁ - (R_r - S - |D₁| - X) + 1` in update Case 2.
-/
def pscCase2G₂ (hp : PSCParams) (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ) : ℕ :=
  let D₁ := D.filter fun n : Fin hp.toRDCDSParams.N ↦ hp.toRDCDSParams.S ≤ n.1
  hp.α'₁ - (hp.toRDCDSParams.R_r - hp.toRDCDSParams.S - D₁.card - X) + 1

/-- Positivity `0 < pscCase2P hp D X` in update Case 2. -/
lemma pscCase2P_pos (hp : PSCParams) {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ}
    (hCase2 : hp.toRDCDSParams.R_r < D.card + X + hp.toRDCDSParams.K_c) :
    0 < pscCase2P hp D X := by dsimp [pscCase2P]; omega

/-- Active Case 2 secondary row-group bound `pscCase2P hp D X ≤ hp.P`. -/
lemma pscCase2P_le (hp : PSCParams) {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ}
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) : pscCase2P hp D X ≤ hp.P := by
  have := hp.omega_eq; have := hp.hSKc; have := hp.hSRr; rw [hp.P_def]; dsimp [pscCase2P]; omega

/-- Unconstrained dropout count plus `X` does not exceed `hp.toRDCDSParams.omega`. -/
lemma pscCase2_D₁X_le_omega (hp : PSCParams) {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ}
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) :
    (D.filter fun n : Fin hp.toRDCDSParams.N ↦ hp.toRDCDSParams.S ≤ n.1).card + X ≤
      hp.toRDCDSParams.omega := by
  have := Finset.card_filter_le D (fun n : Fin hp.toRDCDSParams.N ↦ hp.toRDCDSParams.S ≤ n.1)
  omega

/-- Positivity `0 < pscCase2G₂ hp D X`. -/
lemma pscCase2G₂_pos (hp : PSCParams) (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ) :
    0 < pscCase2G₂ hp D X := Nat.succ_pos _

/-- Active Case 2 secondary block count bound `pscCase2G₂ hp D X ≤ hp.G₂`. -/
lemma pscCase2G₂_le (hp : PSCParams) {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ}
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) : pscCase2G₂ hp D X ≤ hp.G₂ := by
  have := hp.omega_eq; have := hp.hSRr; have := hp.Rr_sub_S_le_α'₁
  have := pscCase2_D₁X_le_omega hp hDX; rw [hp.G₂_def]; dsimp [pscCase2G₂]; omega

/-- Active Case 2 secondary block count bound `pscCase2G₂ hp D X ≤ hp.spec₂.G`. -/
lemma pscCase2G₂_le_spec₂ (hp : PSCParams) {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ}
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) : pscCase2G₂ hp D X ≤ hp.spec₂.G :=
  (pscCase2G₂_le hp hDX).trans hp.spec₂_G.symm.le

/-- Active Case 2 secondary `X`-row security noise family type. -/
abbrev SecNoise₂ (hp : PSCParams) (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ)
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) (F : Type*) :=
  Fin (pscCase2P hp D X) → ∀ k : Fin (pscCase2G₂ hp D X),
    Matrix (Fin X) (Fin (hp.γ' ⟨k.1, k.2.trans_le (pscCase2G₂_le hp hDX)⟩)) F

/-- Definitional security-noise cast for active Case 2 secondary blocks. -/
def castSecNoiseCase2 (hp : PSCParams) {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ}
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) {F : Type*}
    (Z₂_i : ∀ k : Fin (pscCase2G₂ hp D X),
      Matrix (Fin X) (Fin (hp.γ' ⟨k.1, k.2.trans_le (pscCase2G₂_le hp hDX)⟩)) F) :
    ScSecNoise hp.spec₂ X (pscCase2G₂ hp D X) (pscCase2G₂_le_spec₂ hp hDX) F := Z₂_i

/-- Row-threshold truncation bound for active Case 2 secondary blocks in `hp.spec₂`. -/
lemma pscCase2G₂_bound (hp : PSCParams) {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ}
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) :
    hp.spec₂.α ⟨0, hp.spec₂.hG_pos⟩ + X +
      (D.filter fun n : Fin hp.toRDCDSParams.N ↦ hp.toRDCDSParams.S ≤ n.1).card ≤
      hp.spec₂.R_thresh + (pscCase2G₂ hp D X - 1) := by
  have := hp.omega_eq; have := hp.hSRr; have := hp.Rr_sub_S_le_α'₁
  have := pscCase2_D₁X_le_omega hp hDX
  rw [hp.spec₂_α_zero, hp.spec₂_R_thresh]; dsimp [pscCase2G₂]; omega

private lemma pscCase2_last_α' (hp : PSCParams) {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ}
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) :
    let D₁ := D.filter fun n : Fin hp.toRDCDSParams.N ↦ hp.toRDCDSParams.S ≤ n.1
    hp.α' ⟨pscCase2G₂ hp D X - 1,
      by have := pscCase2G₂_pos hp D X; have := pscCase2G₂_le hp hDX; omega⟩ =
      hp.toRDCDSParams.R_r - hp.toRDCDSParams.S - D₁.card - X := by
  have := hp.omega_eq; have := hp.hSRr; have := hp.Rr_sub_S_le_α'₁
  have := pscCase2_D₁X_le_omega hp hDX; rw [hp.α'_def]; dsimp [pscCase2G₂]; omega

/-- Exact column-count sum for the active secondary blocks in update Case 2. -/
theorem pscCase2_sum_γ' (hp : PSCParams) {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ}
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) :
    let D₁ := D.filter fun n : Fin hp.toRDCDSParams.N ↦ hp.toRDCDSParams.S ≤ n.1
    ∑ k : Fin (pscCase2G₂ hp D X), hp.γ' ⟨k.1, k.2.trans_le (pscCase2G₂_le hp hDX)⟩ =
      hp.L' / (hp.toRDCDSParams.R_r - hp.toRDCDSParams.S - D₁.card - X) := by
  intro D₁
  let last : Fin hp.G₂ := ⟨pscCase2G₂ hp D X - 1,
    by have := pscCase2G₂_pos hp D X; have := pscCase2G₂_le hp hDX; omega⟩
  have hsum : ∑ k : Fin (pscCase2G₂ hp D X), hp.γ' ⟨k.1, k.2.trans_le (pscCase2G₂_le hp hDX)⟩ =
      ∑ r : Fin (last.1 + 1), hp.γ' ⟨r.1, by omega⟩ :=
    Fintype.sum_equiv (finCongr (by dsimp [last]; have := pscCase2G₂_pos hp D X; omega))
      _ _ (fun _ ↦ rfl)
  rw [hsum, hp.sum_γ'_eq_lam' last, hp.lam'_def, pscCase2_last_α' hp hDX]

/-- Divisibility `(R_r - S - |D₁| - X) ∣ L'` in update Case 2. -/
theorem pscCase2_dvd_L' (hp : PSCParams) {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ}
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) :
    let D₁ := D.filter fun n : Fin hp.toRDCDSParams.N ↦ hp.toRDCDSParams.S ≤ n.1
    (hp.toRDCDSParams.R_r - hp.toRDCDSParams.S - D₁.card - X) ∣ hp.L' := by
  intro D₁; rw [← pscCase2_last_α' hp hDX]; exact hp.α'_dvd_L' _

private lemma reencodedMsg_add (hp : PSCParams) {F : Type*} [AddCommGroup F]
    (W₁ W₂ : Fin hp.canonicalL → F) (Z₁ Z₁' : FullNoise₁ hp F) (i : Fin hp.P) :
    reencodedMsg hp (W₁ + W₂) (Z₁ + Z₁') i =
      reencodedMsg hp W₁ Z₁ i + reencodedMsg hp W₂ Z₁' i := by
  ext idx; simp only [reencodedMsg_def, Pi.add_apply]; rw [pscGen₁_add]; rfl

private lemma bijective_triangular {α β γ δ : Type*} {f : α → γ} {g : α → β → δ}
    (hf : Function.Bijective f) (hg : ∀ a, Function.Bijective (g a)) :
    Function.Bijective (fun p : α × β ↦ (f p.1, g p.1 p.2)) := by
  refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ ?_, fun ⟨c, d⟩ ↦ ?_⟩
  · have ha : a₁ = a₂ := hf.1 (congrArg Prod.fst h); subst ha
    exact Prod.ext rfl ((hg a₁).1 (congrArg Prod.snd h))
  · obtain ⟨a, ha⟩ := hf.2 c; obtain ⟨b, hb⟩ := (hg a).2 d
    exact ⟨⟨a, b⟩, Prod.ext ha hb⟩

private lemma bijective_pi {ι : Type*} {α β : ι → Type*} {f : ∀ i, α i → β i}
    (hf : ∀ i, Function.Bijective (f i)) :
    Function.Bijective (fun x : ∀ i, α i ↦ fun i ↦ f i (x i)) := by
  refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ?_⟩
  · ext i; exact (hf i).1 (congrFun h i)
  · refine ⟨fun i ↦ Function.surjInv (hf i).2 (y i), ?_⟩
    ext i; exact Function.surjInv_eq (hf i).2 (y i)

/-- Padding lemma for unconstrained security sets: under `S < K_c`, any `X`-subset `𝒳` disjoint
from `D` has its unconstrained part `𝒳.filter (S ≤ ·)` contained in an `X`-subset `𝒳₁_pad` of
available unconstrained servers. -/
theorem exists_uncon_sec_superset (p : RDCDSParams) (hSKc : p.S < p.K_c)
    (D : Finset (Fin p.N)) (X : ℕ) (hDX : D.card + X ≤ p.omega) (𝒳 : Finset (Fin p.N))
    (hdisj : Disjoint 𝒳 D) (h𝒳 : 𝒳.card = X) :
    ∃ 𝒳₁_pad : Finset (Fin p.N),
      𝒳.filter (fun n ↦ p.S ≤ n.1) ⊆ 𝒳₁_pad ∧
        Disjoint 𝒳₁_pad (D.filter fun n ↦ p.S ≤ n.1) ∧
        (∀ n ∈ 𝒳₁_pad, p.S ≤ n.1) ∧ 𝒳₁_pad.card = X := by
  let uncon := Finset.univ.filter fun n : Fin p.N ↦ p.S ≤ n.1
  let D₁ := D.filter fun n : Fin p.N ↦ p.S ≤ n.1
  let A := 𝒳.filter fun n : Fin p.N ↦ p.S ≤ n.1; let B := uncon \ D₁
  have hAB : A ⊆ B := fun n hn ↦ by
    have hn' := Finset.mem_filter.mp hn
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ n, hn'.2⟩, ?_⟩
    intro hnD₁; exact Finset.disjoint_left.mp hdisj hn'.1 (Finset.mem_filter.mp hnD₁).1
  have hA_le : A.card ≤ X := (Finset.card_filter_le _ _).trans_eq h𝒳
  have hSuncon_card : uncon.card = p.N - p.S := by
    rw [← Fintype.card_fin (p.N - p.S), ← Finset.card_univ]
    refine (Finset.card_bij (fun (t : Fin (p.N - p.S)) _ ↦
        (⟨p.S + t.1, by have := p.hS_le; omega⟩ : Fin p.N))
      (fun t _ ↦ by simp only [uncon, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun r hr ↦ ?_)).symm
    simp only [uncon, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact ⟨⟨r.1 - p.S, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  have hD₁_sub : D₁ ⊆ uncon := fun r hr ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2⟩
  have hB_card : B.card = p.N - p.S - D₁.card := by
    rw [Finset.card_sdiff_of_subset hD₁_sub, hSuncon_card]
  have hD₁_le : D₁.card ≤ D.card := Finset.card_filter_le _ _
  have hω : p.omega = p.R_r - p.S - 1 := p.omega_eq_of_lt hSKc
  have hRr_le : p.R_r ≤ p.N := p.hRr_le
  have hrem_le : X - A.card ≤ (B \ A).card := by rw [Finset.card_sdiff_of_subset hAB]; omega
  obtain ⟨S_pad, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hrem_le
  refine ⟨A ∪ S_pad, Finset.subset_union_left, ?_, ?_, ?_⟩
  · refine Finset.disjoint_left.mpr fun n hn hnD₁ ↦ ?_
    rcases Finset.mem_union.mp hn with hnA | hnS
    · exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hnA).1
        (Finset.mem_filter.mp hnD₁).1
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hS_sub hnS)).1).2 hnD₁
  · intro n hn; rcases Finset.mem_union.mp hn with hnA | hnS
    · exact (Finset.mem_filter.mp hnA).2
    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hS_sub hnS)).1).1).2
  · have hdisj_AS : Disjoint A S_pad :=
      Finset.disjoint_left.mpr fun n hnA hnS ↦ (Finset.mem_sdiff.mp (hS_sub hnS)).2 hnA
    rw [Finset.card_union_of_disjoint hdisj_AS, hS_card]; omega

section PSCCase2

variable (hp : PSCParams) {B : ℕ} {F : Type*} [Field F]
  (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
  (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ) (hDX : D.card + X ≤ hp.toRDCDSParams.omega)

/-- Zero-forcing update noise pair `(Z₁_full, Z₂_full)` for `PSCParams` Case 2. -/
noncomputable def pscUpdateCase2Noise (Δ : Fin hp.canonicalL → F)
    (Z₁_sec : SecNoise₁ hp X F) (Z₂_sec : SecNoise₂ hp D X hDX F) :
    FullNoise₁ hp F × FullNoise₂ hp F :=
  let D₁ := D.filter fun n : Fin hp.toRDCDSParams.N ↦ hp.toRDCDSParams.S ≤ n.1
  let Z₁_full := uncastNoise₁ hp (scUpdateNoise hp.spec₁ hp.toRDCDSParams.omega
    hp.spec₁_β (pscC₁ hp cn hB) D X hDX hp.G₁ (spec₁_G_le hp)
    (castMsg₁ hp Δ) (castSecNoise₁ hp Z₁_sec))
  let Z₂_full : FullNoise₂ hp F := fun i ↦
    if hi : i.1 < pscCase2P hp D X then
      uncastNoise₂ hp (scUpdateNoise hp.spec₂ hp.toRDCDSParams.omega hp.spec₂_β
        (pscC₂ hp cn hB) D₁ X (pscCase2_D₁X_le_omega hp hDX) (pscCase2G₂ hp D X)
        (pscCase2G₂_le_spec₂ hp hDX) (castMsg₂ hp (reencodedMsg hp Δ Z₁_full i))
        (castSecNoiseCase2 hp hDX (Z₂_sec ⟨i.1, hi⟩)))
    else 0
  (Z₁_full, Z₂_full)

/-- Definitional unfolding of `pscUpdateCase2Noise`. -/
lemma pscUpdateCase2Noise_def (Δ : Fin hp.canonicalL → F)
    (Z₁_sec : SecNoise₁ hp X F) (Z₂_sec : SecNoise₂ hp D X hDX F) :
    pscUpdateCase2Noise hp cn hB D X hDX Δ Z₁_sec Z₂_sec =
      let D₁ := D.filter fun n : Fin hp.toRDCDSParams.N ↦ hp.toRDCDSParams.S ≤ n.1
      let Z₁_full := uncastNoise₁ hp (scUpdateNoise hp.spec₁ hp.toRDCDSParams.omega
        hp.spec₁_β (pscC₁ hp cn hB) D X hDX hp.G₁ (spec₁_G_le hp)
        (castMsg₁ hp Δ) (castSecNoise₁ hp Z₁_sec))
      (Z₁_full, fun i ↦
        if hi : i.1 < pscCase2P hp D X then
          uncastNoise₂ hp (scUpdateNoise hp.spec₂ hp.toRDCDSParams.omega hp.spec₂_β
            (pscC₂ hp cn hB) D₁ X (pscCase2_D₁X_le_omega hp hDX) (pscCase2G₂ hp D X)
            (pscCase2G₂_le_spec₂ hp hDX) (castMsg₂ hp (reencodedMsg hp Δ Z₁_full i))
            (castSecNoiseCase2 hp hDX (Z₂_sec ⟨i.1, hi⟩)))
        else 0) := rfl

private lemma pscUpdateCase2Noise_fst (Δ : Fin hp.canonicalL → F)
    (Z₁_sec : SecNoise₁ hp X F) (Z₂_sec : SecNoise₂ hp D X hDX F) :
    (pscUpdateCase2Noise hp cn hB D X hDX Δ Z₁_sec Z₂_sec).1 =
      uncastNoise₁ hp (scUpdateNoise hp.spec₁ hp.toRDCDSParams.omega hp.spec₁_β
        (pscC₁ hp cn hB) D X hDX hp.G₁ (spec₁_G_le hp)
        (castMsg₁ hp Δ) (castSecNoise₁ hp Z₁_sec)) := rfl

private lemma pscUpdateCase2Noise_snd_of_lt (Δ : Fin hp.canonicalL → F)
    (Z₁_sec : SecNoise₁ hp X F) (Z₂_sec : SecNoise₂ hp D X hDX F)
    (i : Fin hp.P) (hi : i.1 < pscCase2P hp D X) :
    (pscUpdateCase2Noise hp cn hB D X hDX Δ Z₁_sec Z₂_sec).2 i =
      uncastNoise₂ hp (scUpdateNoise hp.spec₂ hp.toRDCDSParams.omega hp.spec₂_β
        (pscC₂ hp cn hB) (D.filter fun n : Fin hp.toRDCDSParams.N ↦ hp.toRDCDSParams.S ≤ n.1) X
        (pscCase2_D₁X_le_omega hp hDX) (pscCase2G₂ hp D X) (pscCase2G₂_le_spec₂ hp hDX)
        (castMsg₂ hp (reencodedMsg hp Δ
          (pscUpdateCase2Noise hp cn hB D X hDX Δ Z₁_sec Z₂_sec).1 i))
        (castSecNoiseCase2 hp hDX (Z₂_sec ⟨i.1, hi⟩))) := dite_eq_left hi

private lemma pscUpdateCase2Noise_snd_of_ge (Δ : Fin hp.canonicalL → F)
    (Z₁_sec : SecNoise₁ hp X F) (Z₂_sec : SecNoise₂ hp D X hDX F)
    (i : Fin hp.P) (hi : ¬ i.1 < pscCase2P hp D X) :
    (pscUpdateCase2Noise hp cn hB D X hDX Δ Z₁_sec Z₂_sec).2 i = 0 := dite_eq_right hi

/-- Additivity of `pscUpdateCase2Noise`. -/
theorem pscUpdateCase2Noise_add (Δ₁ Δ₂ : Fin hp.canonicalL → F)
    (Z₁ Z₁' : SecNoise₁ hp X F) (Z₂ Z₂' : SecNoise₂ hp D X hDX F) :
    pscUpdateCase2Noise hp cn hB D X hDX (Δ₁ + Δ₂) (Z₁ + Z₁') (Z₂ + Z₂') =
      pscUpdateCase2Noise hp cn hB D X hDX Δ₁ Z₁ Z₂ +
        pscUpdateCase2Noise hp cn hB D X hDX Δ₂ Z₁' Z₂' := by
  have hW₁ : castMsg₁ hp (Δ₁ + Δ₂) = castMsg₁ hp Δ₁ + castMsg₁ hp Δ₂ := rfl
  have hS₁ : castSecNoise₁ hp (Z₁ + Z₁') = castSecNoise₁ hp Z₁ + castSecNoise₁ hp Z₁' := rfl
  have h1 : (pscUpdateCase2Noise hp cn hB D X hDX (Δ₁ + Δ₂) (Z₁ + Z₁') (Z₂ + Z₂')).1 =
      (pscUpdateCase2Noise hp cn hB D X hDX Δ₁ Z₁ Z₂).1 +
        (pscUpdateCase2Noise hp cn hB D X hDX Δ₂ Z₁' Z₂').1 := by
    rw [pscUpdateCase2Noise_fst, pscUpdateCase2Noise_fst, pscUpdateCase2Noise_fst,
      hW₁, hS₁, scUpdateNoise_add, uncastNoise₁_add]
  refine Prod.ext h1 ?_; funext i; rw [Prod.snd_add, Pi.add_apply]
  by_cases hi : i.1 < pscCase2P hp D X
  · rw [pscUpdateCase2Noise_snd_of_lt hp cn hB D X hDX _ _ _ i hi,
      pscUpdateCase2Noise_snd_of_lt hp cn hB D X hDX _ _ _ i hi,
      pscUpdateCase2Noise_snd_of_lt hp cn hB D X hDX _ _ _ i hi, h1, reencodedMsg_add]
    have hW₂ : ∀ u v : Fin hp.L' → F, castMsg₂ hp (u + v) = castMsg₂ hp u + castMsg₂ hp v :=
      fun _ _ ↦ rfl
    have hS₂ : castSecNoiseCase2 hp hDX ((Z₂ + Z₂') ⟨i.1, hi⟩) =
        castSecNoiseCase2 hp hDX (Z₂ ⟨i.1, hi⟩) + castSecNoiseCase2 hp hDX (Z₂' ⟨i.1, hi⟩) := rfl
    rw [hW₂, hS₂, scUpdateNoise_add, uncastNoise₂_add]
  · rw [pscUpdateCase2Noise_snd_of_ge hp cn hB D X hDX _ _ _ i hi,
      pscUpdateCase2Noise_snd_of_ge hp cn hB D X hDX _ _ _ i hi,
      pscUpdateCase2Noise_snd_of_ge hp cn hB D X hDX _ _ _ i hi, add_zero]

/-- `pscUpdateCase2Noise` maps zero inputs `(0, 0, 0)` to `(0, 0)`. -/
theorem pscUpdateCase2Noise_zero :
    pscUpdateCase2Noise hp cn hB D X hDX (0 : Fin hp.canonicalL → F) 0 0 = 0 := by
  have hW₁ : castMsg₁ hp (0 : Fin hp.canonicalL → F) = 0 := rfl
  have hS₁ : castSecNoise₁ hp (0 : SecNoise₁ hp X F) = 0 := rfl
  have h1 : (pscUpdateCase2Noise hp cn hB D X hDX (0 : Fin hp.canonicalL → F) 0 0).1 = 0 := by
    rw [pscUpdateCase2Noise_fst, hW₁, hS₁, scUpdateNoise_zero, uncastNoise₁_zero]
  refine Prod.ext h1 ?_; funext i; rw [Prod.snd_zero, Pi.zero_apply]
  by_cases hi : i.1 < pscCase2P hp D X
  · rw [pscUpdateCase2Noise_snd_of_lt hp cn hB D X hDX _ _ _ i hi, h1]
    have hW : reencodedMsg hp (0 : Fin hp.canonicalL → F) (0 : FullNoise₁ hp F) i = 0 := by
      ext idx; rw [reencodedMsg_def]
      have hM₁ : pscGen₁ hp (0 : Fin hp.canonicalL → F) (0 : FullNoise₁ hp F) = 0 := by
        ext j' r' c'; rw [pscGen₁_def]
        let j₁ : Fin hp.spec₁.G := j'
        change scGen hp.spec₁ (0 : Fin hp.spec₁.L_msg → F) (castNoise₁ hp _) j₁ r' c' = 0
        rw [castNoise₁_zero, scGen_zero]; rfl
      have hvec : (fun r : Fin hp.G₁ ↦ fun col ↦
          pscGen₁ hp (0 : Fin hp.canonicalL → F) (0 : FullNoise₁ hp F) r
            ⟨hp.toRDCDSParams.R_r + hp.G₁ - 1 - r.1 + i.1, pscGen₁_row_bound hp r i⟩ col) = 0 := by
        ext r col; rw [hM₁]; rfl
      rw [hvec, concatVec_zero]; rfl
    have hW₂ : castMsg₂ hp (0 : Fin hp.L' → F) = 0 := rfl
    have hS₂ : castSecNoiseCase2 hp hDX ((0 : SecNoise₂ hp D X hDX F) ⟨i.1, hi⟩) = 0 := rfl
    rw [hW, hW₂, hS₂, scUpdateNoise_zero, uncastNoise₂_zero]
  · exact pscUpdateCase2Noise_snd_of_ge hp cn hB D X hDX _ _ _ i hi

/-- In update Case 2, re-encoded messages `reencodedMsg` vanish for `i.1 ≥ P_act`. -/
theorem reencodedMsg_pscUpdateCase2Noise_eq_zero_of_ge (Δ : Fin hp.canonicalL → F)
    (Z₁_sec : SecNoise₁ hp X F) (Z₂_sec : SecNoise₂ hp D X hDX F)
    (i : Fin hp.P) (hi : pscCase2P hp D X ≤ i.1) :
    reencodedMsg hp Δ (pscUpdateCase2Noise hp cn hB D X hDX Δ Z₁_sec Z₂_sec).1 i = 0 := by
  ext idx; rw [reencodedMsg_def]
  have hvec : (fun r : Fin hp.G₁ ↦ fun col ↦
      pscGen₁ hp Δ (pscUpdateCase2Noise hp cn hB D X hDX Δ Z₁_sec Z₂_sec).1 r
        ⟨hp.toRDCDSParams.R_r + hp.G₁ - 1 - r.1 + i.1, pscGen₁_row_bound hp r i⟩ col) = 0 := by
    ext r col; rw [pscGen₁_def, pscUpdateCase2Noise_fst, castNoise₁_uncastNoise₁]
    have hKc_le := hp.Kc_le_α₁; have hG₁ := hp.G₁_def
    have hrow_ge : hp.spec₁.α r + X + D.card ≤
        hp.toRDCDSParams.R_r + hp.G₁ - 1 - r.1 + i.1 := by
      rw [hp.spec₁_α, hp.α_def]; dsimp [pscCase2P] at hi ⊢; omega
    exact scGen_scUpdateNoise_zero_rows_of_lt hp.spec₁ hp.toRDCDSParams.omega hp.spec₁_β
      (pscC₁ hp cn hB) D X hDX hp.G₁ (spec₁_G_le hp)
      (castMsg₁ hp Δ) (castSecNoise₁ hp Z₁_sec) r r.2 hrow_ge col
  rw [hvec, concatVec_zero]; rfl

/-- In update Case 2, secondary block `pscGen₂ ... i k` vanishes whenever `P_act ≤ i.1` or
`G₂_act ≤ k.1`. -/
theorem pscGen₂_pscUpdateCase2Noise_zero_of_ge (Δ : Fin hp.canonicalL → F)
    (Z₁_sec : SecNoise₁ hp X F) (Z₂_sec : SecNoise₂ hp D X hDX F)
    (i : Fin hp.P) (k : Fin hp.G₂) (hik : pscCase2P hp D X ≤ i.1 ∨ pscCase2G₂ hp D X ≤ k.1) :
    pscGen₂ hp Δ (pscUpdateCase2Noise hp cn hB D X hDX Δ Z₁_sec Z₂_sec).1
      (pscUpdateCase2Noise hp cn hB D X hDX Δ Z₁_sec Z₂_sec).2 i k = 0 := by
  have hof_i : pscCase2P hp D X ≤ i.1 →
      pscGen₂ hp Δ (pscUpdateCase2Noise hp cn hB D X hDX Δ Z₁_sec Z₂_sec).1
        (pscUpdateCase2Noise hp cn hB D X hDX Δ Z₁_sec Z₂_sec).2 i k = 0 := fun hi ↦ by
    have hW := reencodedMsg_pscUpdateCase2Noise_eq_zero_of_ge hp cn hB D X hDX Δ Z₁_sec Z₂_sec i hi
    have hZ := castNoise₂_zero_of_eq hp _
      (pscUpdateCase2Noise_snd_of_ge hp cn hB D X hDX Δ Z₁_sec Z₂_sec i (not_lt_of_ge hi))
    rw [pscGen₂_def, hW, hZ]; exact scGen_zero hp.spec₂ k
  rcases hik with hi | hk
  · exact hof_i hi
  · rcases lt_or_ge i.1 (pscCase2P hp D X) with hi | hi
    · rw [pscGen₂_def, pscUpdateCase2Noise_snd_of_lt hp cn hB D X hDX _ _ _ i hi,
        castNoise₂_uncastNoise₂]
      exact scGen_scUpdateNoise_zero_of_ge hp.spec₂ hp.toRDCDSParams.omega hp.spec₂_β
        (pscC₂ hp cn hB) (D.filter fun n : Fin hp.toRDCDSParams.N ↦ hp.toRDCDSParams.S ≤ n.1) X
        (pscCase2_D₁X_le_omega hp hDX) (pscCase2G₂ hp D X) (pscCase2G₂_le_spec₂ hp hDX)
        (pscCase2G₂_pos hp D X) hp.spec₂_α_step (pscCase2G₂_bound hp hDX) _
        (castSecNoiseCase2 hp hDX (Z₂_sec ⟨i.1, hi⟩)) k hk
    · exact hof_i hi

/-- In update Case 2, dropout servers `n ∈ D` observe `0` in `M₁`. -/
theorem pscGen₁_pscUpdateCase2Noise_drop_zero (Δ : Fin hp.canonicalL → F)
    (Z₁_sec : SecNoise₁ hp X F) (Z₂_sec : SecNoise₂ hp D X hDX F)
    (j : Fin hp.G₁) {n : Fin hp.toRDCDSParams.N} (hn : n ∈ D) :
    (pscC₁ hp cn hB *
      pscGen₁ hp Δ (pscUpdateCase2Noise hp cn hB D X hDX Δ Z₁_sec Z₂_sec).1 j) n = 0 := by
  rw [pscGen₁_def, pscUpdateCase2Noise_fst, castNoise₁_uncastNoise₁]
  exact scGen_scUpdateNoise_drop_zero_of_lt hp.spec₁ hp.toRDCDSParams.omega hp.spec₁_β
    (pscC₁ hp cn hB) D X hDX hp.G₁ (spec₁_G_le hp)
    (fun hr hc ↦ isUnit_cauchyC_castLE_submatrix cn hB hr hc)
    (castMsg₁ hp Δ) (castSecNoise₁ hp Z₁_sec) j j.2 hn

/-- In update Case 2, unconstrained dropout servers `n ∈ D₁` observe `0` in `M₂`. -/
theorem pscGen₂_pscUpdateCase2Noise_drop_zero (Δ : Fin hp.canonicalL → F)
    (Z₁_sec : SecNoise₁ hp X F) (Z₂_sec : SecNoise₂ hp D X hDX F)
    (i : Fin hp.P) (k : Fin hp.G₂) {n : Fin hp.toRDCDSParams.N}
    (hn : n ∈ D.filter fun n : Fin hp.toRDCDSParams.N ↦ hp.toRDCDSParams.S ≤ n.1) :
    (pscC₂ hp cn hB *
      pscGen₂ hp Δ (pscUpdateCase2Noise hp cn hB D X hDX Δ Z₁_sec Z₂_sec).1
        (pscUpdateCase2Noise hp cn hB D X hDX Δ Z₁_sec Z₂_sec).2 i k) n = 0 := by
  by_cases hi : i.1 < pscCase2P hp D X
  · rw [pscGen₂_def, pscUpdateCase2Noise_snd_of_lt hp cn hB D X hDX _ _ _ i hi,
      castNoise₂_uncastNoise₂]
    exact scGen_scUpdateNoise_drop_zero hp.spec₂ hp.toRDCDSParams.omega hp.spec₂_β
      (pscC₂ hp cn hB) (D.filter fun n : Fin hp.toRDCDSParams.N ↦ hp.toRDCDSParams.S ≤ n.1) X
      (pscCase2_D₁X_le_omega hp hDX) (pscCase2G₂ hp D X) (pscCase2G₂_le_spec₂ hp hDX)
      (fun hr hc ↦ isUnit_cauchyC_castLE_submatrix cn (hp.β'_zero_le_β_zero.trans hB) hr hc)
      (pscCase2G₂_pos hp D X) hp.spec₂_α_step (pscCase2G₂_bound hp hDX) _
      (castSecNoiseCase2 hp hDX (Z₂_sec ⟨i.1, hi⟩)) k hn
  · push Not at hi
    rw [pscGen₂_pscUpdateCase2Noise_zero_of_ge hp cn hB D X hDX Δ Z₁_sec Z₂_sec i k
      (Or.inl hi), Matrix.mul_zero]; rfl

/-- Joint bijectivity of `(Z₁_sec, Z₂_sec) ↦ (Q₁(𝒳), Q₂_trunc(𝒳₁_pad))` in update Case 2 for any
fixed increment `Δ`. -/
theorem pscGen_pscUpdateCase2Noise_sec_bijective
    (𝒳 : Finset (Fin hp.toRDCDSParams.N)) (hdisj : Disjoint 𝒳 D) (h𝒳 : 𝒳.card = X)
    (𝒳₁_pad : Finset (Fin hp.toRDCDSParams.N))
    (hdisj₁ : Disjoint 𝒳₁_pad (D.filter fun n : Fin hp.toRDCDSParams.N ↦ hp.toRDCDSParams.S ≤ n.1))
    (h𝒳₁_pad : 𝒳₁_pad.card = X) (Δ : Fin hp.canonicalL → F) :
    Function.Bijective
      (fun Z_sec : SecNoise₁ hp X F × SecNoise₂ hp D X hDX F ↦
        let noise := pscUpdateCase2Noise hp cn hB D X hDX Δ Z_sec.1 Z_sec.2
        ((fun j : Fin hp.G₁ ↦
            ((pscC₁ hp cn hB).submatrix (𝒳.orderEmbOfFin h𝒳) id) * pscGen₁ hp Δ noise.1 j),
         (fun i : Fin (pscCase2P hp D X) ↦ fun k : Fin (pscCase2G₂ hp D X) ↦
            ((pscC₂ hp cn hB).submatrix (𝒳₁_pad.orderEmbOfFin h𝒳₁_pad) id) *
              pscGen₂ hp Δ noise.1 noise.2
                ⟨i.1, i.2.trans_le (pscCase2P_le hp hDX)⟩
                ⟨k.1, k.2.trans_le (pscCase2G₂_le hp hDX)⟩))) := by
  let D₁ := D.filter fun n : Fin hp.toRDCDSParams.N ↦ hp.toRDCDSParams.S ≤ n.1
  let f : SecNoise₁ hp X F → SecNoise₁ hp X F :=
    fun Z₁_sec j ↦ ((pscC₁ hp cn hB).submatrix (𝒳.orderEmbOfFin h𝒳) id) *
      scGen hp.spec₁ (castMsg₁ hp Δ) (scUpdateNoise hp.spec₁ hp.toRDCDSParams.omega
        hp.spec₁_β (pscC₁ hp cn hB) D X hDX hp.G₁ (spec₁_G_le hp)
        (castMsg₁ hp Δ) (castSecNoise₁ hp Z₁_sec)) j
  have hf : Function.Bijective f :=
    scGen_scUpdateNoise_sec_bijective hp.spec₁ hp.toRDCDSParams.omega hp.spec₁_β
      (pscC₁ hp cn hB) D X hDX hp.G₁ (spec₁_G_le hp)
      (fun hr hc ↦ isUnit_cauchyC_castLE_submatrix cn hB hr hc) 𝒳 hdisj h𝒳 (castMsg₁ hp Δ)
  let g_i : SecNoise₁ hp X F → (i : Fin (pscCase2P hp D X)) →
      (∀ k : Fin (pscCase2G₂ hp D X),
        Matrix (Fin X) (Fin (hp.γ' ⟨k.1, k.2.trans_le (pscCase2G₂_le hp hDX)⟩)) F) →
      (∀ k : Fin (pscCase2G₂ hp D X),
        Matrix (Fin X) (Fin (hp.γ' ⟨k.1, k.2.trans_le (pscCase2G₂_le hp hDX)⟩)) F) :=
    fun Z₁_sec i Z₂_i k ↦
      let W' := castMsg₂ hp (reencodedMsg hp Δ
        (pscUpdateCase2Noise hp cn hB D X hDX Δ Z₁_sec 0).1
        ⟨i.1, i.2.trans_le (pscCase2P_le hp hDX)⟩)
      ((pscC₂ hp cn hB).submatrix (𝒳₁_pad.orderEmbOfFin h𝒳₁_pad) id) *
        scGen hp.spec₂ W' (scUpdateNoise hp.spec₂ hp.toRDCDSParams.omega hp.spec₂_β
          (pscC₂ hp cn hB) D₁ X (pscCase2_D₁X_le_omega hp hDX) (pscCase2G₂ hp D X)
          (pscCase2G₂_le_spec₂ hp hDX) W' (castSecNoiseCase2 hp hDX Z₂_i))
          ⟨k.1, k.2.trans_le (pscCase2G₂_le_spec₂ hp hDX)⟩
  have hg : ∀ Z₁_sec : SecNoise₁ hp X F,
      Function.Bijective (fun Z₂_sec : SecNoise₂ hp D X hDX F ↦ fun i ↦ g_i Z₁_sec i (Z₂_sec i)) :=
    fun Z₁_sec ↦ bijective_pi fun i ↦
      scGen_scUpdateNoise_sec_bijective hp.spec₂ hp.toRDCDSParams.omega hp.spec₂_β
        (pscC₂ hp cn hB) D₁ X (pscCase2_D₁X_le_omega hp hDX) (pscCase2G₂ hp D X)
        (pscCase2G₂_le_spec₂ hp hDX)
        (fun hr hc ↦ isUnit_cauchyC_castLE_submatrix cn (hp.β'_zero_le_β_zero.trans hB) hr hc)
        𝒳₁_pad hdisj₁ h𝒳₁_pad _
  have heq :
      (fun Z_sec : SecNoise₁ hp X F × SecNoise₂ hp D X hDX F ↦
        let noise := pscUpdateCase2Noise hp cn hB D X hDX Δ Z_sec.1 Z_sec.2
        ((fun j : Fin hp.G₁ ↦
            ((pscC₁ hp cn hB).submatrix (𝒳.orderEmbOfFin h𝒳) id) * pscGen₁ hp Δ noise.1 j),
         (fun i : Fin (pscCase2P hp D X) ↦ fun k : Fin (pscCase2G₂ hp D X) ↦
            ((pscC₂ hp cn hB).submatrix (𝒳₁_pad.orderEmbOfFin h𝒳₁_pad) id) *
              pscGen₂ hp Δ noise.1 noise.2
                ⟨i.1, i.2.trans_le (pscCase2P_le hp hDX)⟩
                ⟨k.1, k.2.trans_le (pscCase2G₂_le hp hDX)⟩))) =
      (fun Z_sec ↦ (f Z_sec.1, fun i ↦ g_i Z_sec.1 i (Z_sec.2 i))) := by
    funext ⟨Z₁_sec, Z₂_sec⟩; refine Prod.ext ?_ ?_
    · ext j r col; dsimp [f]
      rw [pscGen₁_def, pscUpdateCase2Noise_fst, castNoise₁_uncastNoise₁]; rfl
    · ext i k r col; dsimp [g_i, D₁]
      rw [pscGen₂_def, pscUpdateCase2Noise_snd_of_lt hp cn hB D X hDX Δ Z₁_sec Z₂_sec
        ⟨i.1, i.2.trans_le (pscCase2P_le hp hDX)⟩ i.2, castNoise₂_uncastNoise₂]; rfl
  rw [heq]; exact bijective_triangular hf hg

end PSCCase2

/-! #### 3. Homogeneous Update Scheme (`HomParams`) -/

/-- Number of active blocks `G₁_act = α₁ - (R_r - |D| - X) + 1` in the homogeneous update scheme.
-/
def homG₁ (hp : HomParams) (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ) : ℕ :=
  hp.α₁ - (hp.toRDCDSParams.R_r - D.card - X) + 1

/-- Positivity `0 < homG₁ hp D X`. -/
lemma homG₁_pos (hp : HomParams) (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ) :
    0 < homG₁ hp D X := Nat.succ_pos _

/-- Active homogeneous block count bound `homG₁ hp D X ≤ hp.G₁`. -/
lemma homG₁_le (hp : HomParams) {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ}
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) : homG₁ hp D X ≤ hp.G₁ := by
  have := hp.omega_eq; have := hp.hKcRr; have := hp.Rr_le_α₁
  rw [hp.G₁_def]; dsimp [homG₁]; omega

/-- Active homogeneous block count bound `homG₁ hp D X ≤ hp.specHom.G`. -/
lemma homG₁_le_specHom (hp : HomParams) {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ}
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) : homG₁ hp D X ≤ hp.specHom.G :=
  (homG₁_le hp hDX).trans hp.specHom_G.symm.le

/-- Active homogeneous `X`-row security noise family type. -/
abbrev HomSecNoise (hp : HomParams) (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ)
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) (F : Type*) :=
  ∀ j : Fin (homG₁ hp D X),
    Matrix (Fin X) (Fin (hp.γ ⟨j.1, j.2.trans_le (homG₁_le hp hDX)⟩)) F

/-- Definitional security-noise cast from `hp.γ` to `hp.specHom.γ`. -/
def castSecNoiseHom (hp : HomParams) {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ}
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) {F : Type*} (Z : HomSecNoise hp D X hDX F) :
    ScSecNoise hp.specHom X (homG₁ hp D X) (homG₁_le_specHom hp hDX) F := Z

/-- Row-threshold truncation bound for active homogeneous blocks in `hp.specHom`. -/
lemma homG₁_bound (hp : HomParams) {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ}
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) :
    hp.specHom.α ⟨0, hp.specHom.hG_pos⟩ + X + D.card ≤
      hp.specHom.R_thresh + (homG₁ hp D X - 1) := by
  have := hp.omega_eq; have := hp.hKcRr; have := hp.Rr_le_α₁
  rw [hp.specHom_α_zero, hp.specHom_R_thresh]; dsimp [homG₁]; omega

private lemma hom_last_α (hp : HomParams) {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ}
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) :
    hp.α ⟨homG₁ hp D X - 1,
      by have := homG₁_pos hp D X; have := homG₁_le hp hDX; omega⟩ =
      hp.toRDCDSParams.R_r - D.card - X := by
  have := hp.omega_eq; have := hp.hKcRr; have := hp.Rr_le_α₁
  rw [hp.α_def]; dsimp [homG₁]; omega

/-- Exact column-count sum for the active blocks in the homogeneous update scheme. -/
theorem hom_sum_γ (hp : HomParams) {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ}
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) :
    ∑ j : Fin (homG₁ hp D X), hp.γ ⟨j.1, j.2.trans_le (homG₁_le hp hDX)⟩ =
      hp.canonicalL / (hp.toRDCDSParams.R_r - D.card - X) := by
  let last : Fin hp.G₁ := ⟨homG₁ hp D X - 1,
    by have := homG₁_pos hp D X; have := homG₁_le hp hDX; omega⟩
  have hsum : ∑ j : Fin (homG₁ hp D X), hp.γ ⟨j.1, j.2.trans_le (homG₁_le hp hDX)⟩ =
      ∑ r : Fin (last.1 + 1), hp.γ ⟨r.1, by omega⟩ :=
    Fintype.sum_equiv (finCongr (by dsimp [last]; have := homG₁_pos hp D X; omega))
      _ _ (fun _ ↦ rfl)
  rw [hsum, hp.sum_γ_eq_lam last, hp.lam_def, hom_last_α hp hDX]

/-- Divisibility `(R_r - |D| - X) ∣ L` in the homogeneous update scheme. -/
theorem hom_dvd_canonicalL (hp : HomParams) {D : Finset (Fin hp.toRDCDSParams.N)} {X : ℕ}
    (hDX : D.card + X ≤ hp.toRDCDSParams.omega) :
    (hp.toRDCDSParams.R_r - D.card - X) ∣ hp.canonicalL := by
  rw [← hom_last_α hp hDX]; exact hp.α_dvd_canonicalL _

section HomUpdate

variable (hp : HomParams) {B : ℕ} {F : Type*} [Field F]
  (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.specHom.R_rows ≤ B)
  (D : Finset (Fin hp.toRDCDSParams.N)) (X : ℕ) (hDX : D.card + X ≤ hp.toRDCDSParams.omega)

/-- Zero-forcing update noise matrices for `HomParams`. -/
noncomputable def homUpdateNoise (Δ : Fin hp.canonicalL → F) (Z_sec : HomSecNoise hp D X hDX F) :
    ∀ j : Fin hp.G₁, Matrix (Fin (hp.specHom.β j - hp.specHom.α j)) (Fin (hp.γ j)) F :=
  scUpdateNoise hp.specHom hp.toRDCDSParams.omega hp.specHom_β
    (homC hp cn hB) D X hDX (homG₁ hp D X) (homG₁_le_specHom hp hDX)
    (castMsgHom hp Δ) (castSecNoiseHom hp hDX Z_sec)

/-- Definitional unfolding of `homUpdateNoise`. -/
lemma homUpdateNoise_def (Δ : Fin hp.canonicalL → F) (Z_sec : HomSecNoise hp D X hDX F) :
    homUpdateNoise hp cn hB D X hDX Δ Z_sec =
      scUpdateNoise hp.specHom hp.toRDCDSParams.omega hp.specHom_β
        (homC hp cn hB) D X hDX (homG₁ hp D X) (homG₁_le_specHom hp hDX)
        (castMsgHom hp Δ) (castSecNoiseHom hp hDX Z_sec) := rfl

/-- Additivity of `homUpdateNoise`. -/
theorem homUpdateNoise_add (Δ₁ Δ₂ : Fin hp.canonicalL → F)
    (Z₁ Z₂ : HomSecNoise hp D X hDX F) :
    homUpdateNoise hp cn hB D X hDX (Δ₁ + Δ₂) (Z₁ + Z₂) =
      homUpdateNoise hp cn hB D X hDX Δ₁ Z₁ + homUpdateNoise hp cn hB D X hDX Δ₂ Z₂ := by
  ext j r c; rw [homUpdateNoise_def, homUpdateNoise_def, homUpdateNoise_def]
  have hW : castMsgHom hp (Δ₁ + Δ₂) = castMsgHom hp Δ₁ + castMsgHom hp Δ₂ := rfl
  have hZ : castSecNoiseHom hp hDX (Z₁ + Z₂) =
      castSecNoiseHom hp hDX Z₁ + castSecNoiseHom hp hDX Z₂ := rfl
  rw [hW, hZ, scUpdateNoise_add]; rfl

/-- `homUpdateNoise` maps zero inputs `(0, 0)` to `0`. -/
theorem homUpdateNoise_zero :
    homUpdateNoise hp cn hB D X hDX (0 : Fin hp.canonicalL → F) 0 = 0 := by
  ext j r c; rw [homUpdateNoise_def]
  have hW : castMsgHom hp (0 : Fin hp.canonicalL → F) = 0 := rfl
  have hZ : castSecNoiseHom hp hDX (0 : HomSecNoise hp D X hDX F) = 0 := rfl
  rw [hW, hZ, scUpdateNoise_zero]; rfl

/-- In the homogeneous update scheme, blocks `j ≥ homG₁` vanish identically. -/
theorem hom_scGen_zero_of_ge (Δ : Fin hp.canonicalL → F) (Z_sec : HomSecNoise hp D X hDX F)
    (j : Fin hp.G₁) (hj : homG₁ hp D X ≤ j.1) :
    scGen hp.specHom Δ (homUpdateNoise hp cn hB D X hDX Δ Z_sec) j = 0 :=
  scGen_scUpdateNoise_zero_of_ge hp.specHom hp.toRDCDSParams.omega hp.specHom_β
    (homC hp cn hB) D X hDX (homG₁ hp D X) (homG₁_le_specHom hp hDX) (homG₁_pos hp D X)
    hp.specHom_α_step (homG₁_bound hp hDX) (castMsgHom hp Δ) (castSecNoiseHom hp hDX Z_sec) j hj

/-- In the homogeneous update scheme, dropout servers `n ∈ D` observe `0` across all blocks. -/
theorem hom_scGen_drop_zero (Δ : Fin hp.canonicalL → F) (Z_sec : HomSecNoise hp D X hDX F)
    (j : Fin hp.G₁) {n : Fin hp.toRDCDSParams.N} (hn : n ∈ D) :
    (homC hp cn hB * scGen hp.specHom Δ (homUpdateNoise hp cn hB D X hDX Δ Z_sec) j) n = 0 :=
  scGen_scUpdateNoise_drop_zero hp.specHom hp.toRDCDSParams.omega hp.specHom_β
    (homC hp cn hB) D X hDX (homG₁ hp D X) (homG₁_le_specHom hp hDX)
    (fun hr hc ↦ isUnit_cauchyC_castLE_submatrix cn hB hr hc)
    (homG₁_pos hp D X) hp.specHom_α_step (homG₁_bound hp hDX)
    (castMsgHom hp Δ) (castSecNoiseHom hp hDX Z_sec) j hn

/-- Bijectivity of `Z_sec ↦ Q(𝒳)` in the homogeneous update scheme for any fixed `Δ`. -/
theorem hom_scGen_sec_bijective
    (𝒳 : Finset (Fin hp.toRDCDSParams.N)) (hdisj : Disjoint 𝒳 D) (h𝒳 : 𝒳.card = X)
    (Δ : Fin hp.canonicalL → F) :
    Function.Bijective
      (fun Z_sec : HomSecNoise hp D X hDX F ↦ fun j : Fin (homG₁ hp D X) ↦
        ((homC hp cn hB).submatrix (𝒳.orderEmbOfFin h𝒳) id) *
          scGen hp.specHom Δ (homUpdateNoise hp cn hB D X hDX Δ Z_sec)
            ⟨j.1, j.2.trans_le (homG₁_le hp hDX)⟩) :=
  scGen_scUpdateNoise_sec_bijective hp.specHom hp.toRDCDSParams.omega hp.specHom_β
    (homC hp cn hB) D X hDX (homG₁ hp D X) (homG₁_le_specHom hp hDX)
    (fun hr hc ↦ isUnit_cauchyC_castLE_submatrix cn hB hr hc) 𝒳 hdisj h𝒳 (castMsgHom hp Δ)

end HomUpdate

end SpecializedUpdate

end Papers.arxiv_2511_08278
