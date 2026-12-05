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

public import Papers.arxiv_2511_08278.CauchyStaircase

/-!
# Heterogeneous and Homogeneous Cauchy-Staircase Coding Schemes for RDCDS

Parameterizations, re-encoding generator (`PSCGen`), and algebraic read-decoding theorems for both
the partially storage-constrained regime (`PSCParams`, $S < K_c$) and the homogeneous regime
(`HomParams`, $K_c \le S$) of Robust Dynamic Coded Distributed Storage (`arXiv:2511.08278v1`,
`rdcds.tex`).

## Main declarations

- **Column-width sequence**: `consecγ`.
- **Repaired heterogeneous parameters and `PSCGen`**: `PSCParams`, `PSCParams.α₁`,
  `PSCParams.G₁`, `PSCParams.α`, `PSCParams.β`, `PSCParams.P`, `PSCParams.α'₁`,
  `PSCParams.G₂`, `PSCParams.α'`, `PSCParams.β'`, `PSCParams.canonicalL`, `PSCParams.L'`,
  `PSCParams.γ`, `PSCParams.lam`, `PSCParams.γ'`, `PSCParams.lam'`, `PSCParams.spec₁`,
  `PSCParams.spec₂`, `castNoise₁`, `castNoise₂`, `pscGen₁`, `reencodedMsg`, `pscGen₂`, `pscGen`,
  `pscGen_add`, `pscGen_zero`, `pscGen_decode_case1`, `pscGen_decode_case2`.
- **Homogeneous parameters and decoding**: `HomParams`, `HomParams.specHom`, `hom_decode`.
- **Concrete parameter instances and witnesses**: `motExPSC`, `motivating_example_params`,
  `unrepPSC₁`, `unrepPSC₂`, `unrepaired_params_fail_witness`.

## Source correspondence

In `rdcds.tex` (`arXiv:2511.08278v1`):
- Section III (`Remark \ref{remark:homogeneous}`): `HomParams`, `HomParams.specHom`, `hom_decode`.
- Section V-A (`Motivating Example`): `motExPSC`, `motivating_example_params` checking
  `(7, 5, 6, 2)`.
- Section V-B (`General Scheme`, Algorithm `alg:recode`, read decoding Cases 1–2): `PSCParams`,
  `pscGen`, `pscGen_decode_case1`, `pscGen_decode_case2`.

## Formalization Notes

In `rdcds.tex` (`arXiv:2511.08278v1`), Section V-B:
1. When $2 R_r > N + S + 1$ (e.g., $(N, R_r, S, K_c) = (8, 7, 3, 4)$ or $(8, 7, 3, 5)$),
   $\alpha_1 = \max(K_c, N - \Omega)$ and $\alpha'_1 = N - S - \Omega$ fall below $R_r$ and
   $R_r - S$, making $G_1^{(t)}$ and $G_2^{(t)}$ nonpositive and $\beta'_1 > N - S$
   (invalidating $\mathbf{C}(n, [N-S])\mathbf{M}_2$). Setting
   $\alpha_1 = \max(K_c, N - \Omega, R_r)$, $\alpha'_1 = \max(N - S - \Omega, R_r - S)$,
   $J = \alpha_1 - (N - \Omega) + |\mathcal{D}| + 1$,
   $J_2 = \alpha'_1 - (N - S - \Omega) + |\mathcal{D}_1| + 1$, and encoding $\mathbf{M}_2$ with
   $\beta'_1 \le \beta_1$ Cauchy columns repairs all regimes while agreeing identically with
   Section V-B whenever $2 R_r \le N + S + 1$.
2. In Algorithm 2 (`PSCGen`), line 738 indexes row $R_r + G_1 - 1 + i - j$ of $\mathbf{M}_{1,j}$
   instead of $R_r + G_1 + i - j$ (1-indexed), which on $(7, 5, 6, 2)$ selects row 5 instead of
   row 6 ($W_{31..36}$). The repaired 0-indexed row `p.R_r + hp.G₁ - 1 - j.1 + i.1` matches the
   motivating example and two-stage read decoding.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2511_08278

/-! ### 1. Consecutive Block Widths, `PSCParams`, `PSCGen`, and `HomParams` -/

section ParametersAndPSCGen

private lemma consec_mul_dvd {a M : ℕ} (ha : a ∣ M) (ha1 : a + 1 ∣ M) : a * (a + 1) ∣ M := by
  have hcop : Nat.Coprime a (a + 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h := Nat.dvd_sub (Nat.gcd_dvd_right a (a + 1)) (Nat.gcd_dvd_left a (a + 1))
    rw [Nat.add_sub_cancel_left] at h
    exact Nat.eq_one_of_dvd_one h
  exact hcop.mul_dvd_of_dvd_of_dvd ha ha1

/-- Column width sequence `γ_i` for descending consecutive block heights `α₁ - i`. -/
def consecγ (α₁ L i : ℕ) : ℕ :=
  if i = 0 then L / α₁ else L / ((α₁ - i) * (α₁ - (i - 1)))

private lemma consec_succ_mul_dvd {α₁ G L k : ℕ} (hG : G ≤ α₁) (hk : k + 1 < G)
    (hdvd : ∀ i, i < G → (α₁ - i) ∣ L) : (α₁ - (k + 1)) * (α₁ - k) ∣ L := by
  have hsucc : α₁ - k = (α₁ - (k + 1)) + 1 := by omega
  rw [hsucc]
  exact consec_mul_dvd (hdvd (k + 1) hk) (hsucc ▸ hdvd k (Nat.lt_of_succ_lt hk))

private lemma consec_sum_γ_eq_lam (α₁ G L : ℕ) (hG : G ≤ α₁)
    (hdvd : ∀ i, i < G → (α₁ - i) ∣ L) (i : ℕ) (hi : i < G) :
    ∑ r : Fin (i + 1), consecγ α₁ L r.1 = L / (α₁ - i) := by
  induction i with
  | zero => rw [Fin.sum_univ_one]; simp [consecγ]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (Nat.lt_of_succ_lt hi)]
    have hdiv := consec_succ_mul_dvd hG hi hdvd
    let a := α₁ - (k + 1); let q := L / (a * (α₁ - k))
    have ha_pos : 0 < a := by dsimp [a]; omega
    have hαk_pos : 0 < α₁ - k := by omega
    have hL : L = (a * (α₁ - k)) * q := (Nat.mul_div_cancel' hdiv).symm
    have hαk : α₁ - k = a + 1 := by dsimp [a]; omega
    have hlam_k : L / (α₁ - k) = a * q := by
      rw [hL, mul_comm a (α₁ - k), mul_assoc, mul_comm (α₁ - k), Nat.mul_div_cancel _ hαk_pos]
    have hγ_succ : consecγ α₁ L (k + 1) = q := by simp [consecγ, q, a]
    have hlam_succ : L / a = (a + 1) * q := by
      rw [hL, mul_assoc, mul_comm a, Nat.mul_div_cancel _ ha_pos, hαk]
    rw [hlam_k, hγ_succ, hlam_succ]; ring

private lemma consec_α_mul_γ_succ (α₁ G L : ℕ) (hG : G ≤ α₁)
    (hdvd : ∀ i, i < G → (α₁ - i) ∣ L) (k : ℕ) (hk : k + 1 < G) :
    (α₁ - (k + 1)) * consecγ α₁ L (k + 1) = ∑ r : Fin (k + 1), consecγ α₁ L r.1 := by
  rw [consec_sum_γ_eq_lam α₁ G L hG hdvd k (Nat.lt_of_succ_lt hk)]
  have hdiv := consec_succ_mul_dvd hG hk hdvd
  let a := α₁ - (k + 1); let q := L / (a * (α₁ - k))
  have hαk_pos : 0 < α₁ - k := by omega
  have hL : L = (a * (α₁ - k)) * q := (Nat.mul_div_cancel' hdiv).symm
  have hγ : consecγ α₁ L (k + 1) = q := by simp [consecγ, q, a]
  have hlam : L / (α₁ - k) = a * q := by
    rw [hL, mul_comm a (α₁ - k), mul_assoc, mul_comm (α₁ - k), Nat.mul_div_cancel _ hαk_pos]
  rw [hγ, hlam]

/-- Parameters for the partially storage-constrained staircase scheme (`S < K_c` and `S < R_r`). -/
structure PSCParams where
  /-- Underlying RDCDS parameters. -/
  toRDCDSParams : RDCDSParams
  /-- Partially constrained regime: `S < K_c`. -/
  hSKc : toRDCDSParams.S < toRDCDSParams.K_c
  /-- Recoverability requirement: `S < R_r`. -/
  hSRr : toRDCDSParams.S < toRDCDSParams.R_r

namespace PSCParams

/-- Effective parameter `Ω = R_r - S - 1` for `PSCParams`. -/
lemma omega_eq (hp : PSCParams) :
    hp.toRDCDSParams.omega = hp.toRDCDSParams.R_r - hp.toRDCDSParams.S - 1 :=
  hp.toRDCDSParams.omega_eq_of_lt hp.hSKc

/-- Repaired first block top height `α₁ = max K_c (max (N - Ω) R_r)`. -/
def α₁ (hp : PSCParams) : ℕ :=
  let p := hp.toRDCDSParams; max p.K_c (max (p.N - p.omega) p.R_r)

/-- Bound `K_c ≤ α₁` for `PSCParams`. -/
lemma Kc_le_α₁ (hp : PSCParams) : hp.toRDCDSParams.K_c ≤ hp.α₁ := le_max_left _ _

/-- Bound `N - Ω ≤ α₁` for `PSCParams`. -/
lemma N_sub_omega_le_α₁ (hp : PSCParams) :
    hp.toRDCDSParams.N - hp.toRDCDSParams.omega ≤ hp.α₁ :=
  le_trans (le_max_left _ _) (le_max_right _ _)

/-- Bound `R_r ≤ α₁` for `PSCParams`. -/
lemma Rr_le_α₁ (hp : PSCParams) : hp.toRDCDSParams.R_r ≤ hp.α₁ :=
  le_trans (le_max_right _ _) (le_max_right _ _)

/-- When `2 * R_r ≤ N + S + 1`, the repaired `α₁` coincides with `max K_c (N - Ω)`. -/
lemma α₁_eq_of_two_mul_Rr_le (hp : PSCParams)
    (h : 2 * hp.toRDCDSParams.R_r ≤ hp.toRDCDSParams.N + hp.toRDCDSParams.S + 1) :
    hp.α₁ = max hp.toRDCDSParams.K_c (hp.toRDCDSParams.N - hp.toRDCDSParams.omega) := by
  have hω := hp.omega_eq; have hSRr := hp.hSRr
  exact congrArg (max _) (max_eq_left (by omega))

/-- Number of blocks `G₁ = α₁ - K_c + 1` in `M₁`. -/
def G₁ (hp : PSCParams) : ℕ := hp.α₁ - hp.toRDCDSParams.K_c + 1

/-- Definitional unfolding of `PSCParams.G₁`. -/
lemma G₁_def (hp : PSCParams) : hp.G₁ = hp.α₁ - hp.toRDCDSParams.K_c + 1 := rfl

/-- Positivity `0 < hp.G₁`. -/
lemma G₁_pos (hp : PSCParams) : 0 < hp.G₁ := Nat.succ_pos _

/-- Bound `hp.G₁ ≤ hp.α₁`. -/
lemma G₁_le_α₁ (hp : PSCParams) : hp.G₁ ≤ hp.α₁ := by
  have := hp.toRDCDSParams.Kc_pos; have := hp.Kc_le_α₁; dsimp [G₁]; omega

/-- Top row count `α i = α₁ - i` for block `i : Fin G₁`. -/
def α (hp : PSCParams) (i : Fin hp.G₁) : ℕ := hp.α₁ - i.1

/-- Definitional unfolding of `PSCParams.α`. -/
lemma α_def (hp : PSCParams) (i : Fin hp.G₁) : hp.α i = hp.α₁ - i.1 := rfl

/-- Positivity `0 < hp.α i` for every primary block `i`. -/
lemma α_pos (hp : PSCParams) (i : Fin hp.G₁) : 0 < hp.α i := by
  have := hp.toRDCDSParams.Kc_pos; have := hp.Kc_le_α₁; have hi := i.2; dsimp [α, G₁] at *; omega

/-- Active row count `β i = α i + Ω` for block `i : Fin G₁`. -/
def β (hp : PSCParams) (i : Fin hp.G₁) : ℕ := hp.α i + hp.toRDCDSParams.omega

/-- Definitional unfolding of `PSCParams.β`. -/
lemma β_def (hp : PSCParams) (i : Fin hp.G₁) : hp.β i = hp.α i + hp.toRDCDSParams.omega := rfl

/-- Number of re-encoded parity rows `P = K_c - S - 1`. -/
def P (hp : PSCParams) : ℕ := hp.toRDCDSParams.K_c - hp.toRDCDSParams.S - 1

/-- Definitional unfolding of `PSCParams.P`. -/
lemma P_def (hp : PSCParams) : hp.P = hp.toRDCDSParams.K_c - hp.toRDCDSParams.S - 1 := rfl

/-- Repaired first block top height `α'₁ = max (N - S - Ω) (R_r - S)` for `M₂`. -/
def α'₁ (hp : PSCParams) : ℕ :=
  let p := hp.toRDCDSParams; max (p.N - p.S - p.omega) (p.R_r - p.S)

/-- Bound `N - S - Ω ≤ α'₁` for `PSCParams`. -/
lemma N_sub_S_sub_omega_le_α'₁ (hp : PSCParams) :
    hp.toRDCDSParams.N - hp.toRDCDSParams.S - hp.toRDCDSParams.omega ≤ hp.α'₁ := le_max_left _ _

/-- Bound `R_r - S ≤ α'₁` for `PSCParams`. -/
lemma Rr_sub_S_le_α'₁ (hp : PSCParams) :
    hp.toRDCDSParams.R_r - hp.toRDCDSParams.S ≤ hp.α'₁ := le_max_right _ _

/-- When `2 * R_r ≤ N + S + 1`, `α'₁ = N - S - Ω`. -/
lemma α'₁_eq_of_two_mul_Rr_le (hp : PSCParams)
    (h : 2 * hp.toRDCDSParams.R_r ≤ hp.toRDCDSParams.N + hp.toRDCDSParams.S + 1) :
    hp.α'₁ = hp.toRDCDSParams.N - hp.toRDCDSParams.S - hp.toRDCDSParams.omega := by
  have hω := hp.omega_eq; have hSRr := hp.hSRr; exact max_eq_left (by omega)

/-- Number of blocks `G₂ = α'₁` in each `M'_i`. -/
def G₂ (hp : PSCParams) : ℕ := hp.α'₁

/-- Definitional unfolding of `PSCParams.G₂`. -/
lemma G₂_def (hp : PSCParams) : hp.G₂ = hp.α'₁ := rfl

/-- Positivity `0 < hp.G₂`. -/
lemma G₂_pos (hp : PSCParams) : 0 < hp.G₂ := by
  have := hp.hSRr; have := hp.Rr_sub_S_le_α'₁; dsimp [G₂]; omega

/-- Top row count `α' j = α'₁ - j` for block `j : Fin G₂`. -/
def α' (hp : PSCParams) (j : Fin hp.G₂) : ℕ := hp.α'₁ - j.1

/-- Definitional unfolding of `PSCParams.α'`. -/
lemma α'_def (hp : PSCParams) (j : Fin hp.G₂) : hp.α' j = hp.α'₁ - j.1 := rfl

/-- Positivity `0 < hp.α' j` for every secondary block `j`. -/
lemma α'_pos (hp : PSCParams) (j : Fin hp.G₂) : 0 < hp.α' j := by
  have hj := j.2; dsimp [α', G₂] at *; omega

/-- Active row count `β' j = α' j + Ω` for block `j : Fin G₂`. -/
def β' (hp : PSCParams) (j : Fin hp.G₂) : ℕ := hp.α' j + hp.toRDCDSParams.omega

/-- Definitional unfolding of `PSCParams.β'`. -/
lemma β'_def (hp : PSCParams) (j : Fin hp.G₂) : hp.β' j = hp.α' j + hp.toRDCDSParams.omega := rfl

/-- When `2 * R_r ≤ N + S + 1`, `β' 0 = N - S`. -/
lemma β'_zero_eq_of_two_mul_Rr_le (hp : PSCParams)
    (h : 2 * hp.toRDCDSParams.R_r ≤ hp.toRDCDSParams.N + hp.toRDCDSParams.S + 1) :
    hp.β' ⟨0, hp.G₂_pos⟩ = hp.toRDCDSParams.N - hp.toRDCDSParams.S := by
  have hω := hp.omega_eq; have hSRr := hp.hSRr; have := hp.toRDCDSParams.hRr_le
  simp only [β', α', Nat.sub_zero, hp.α'₁_eq_of_two_mul_Rr_le h]; omega

/-- `β' 0 ≤ β 0`: `M₂` uses at most as many Cauchy columns as `M₁`. -/
lemma β'_zero_le_β_zero (hp : PSCParams) : hp.β' ⟨0, hp.G₂_pos⟩ ≤ hp.β ⟨0, hp.G₁_pos⟩ := by
  dsimp [β', α', α'₁, β, α, α₁]; omega

/-- Least common multiple of `(α i)_{i ∈ Fin G₁}`. -/
def lcm₁ (hp : PSCParams) : ℕ := Finset.univ.lcm hp.α

/-- Least common multiple of `(α' j)_{j ∈ Fin G₂}`. -/
def lcm₂ (hp : PSCParams) : ℕ := Finset.univ.lcm hp.α'

/-- Positivity `0 < hp.lcm₁`. -/
lemma lcm₁_pos (hp : PSCParams) : 0 < hp.lcm₁ := by
  refine Nat.pos_of_ne_zero ?_
  rw [lcm₁, ne_eq, Finset.lcm_eq_zero_iff]; rintro ⟨i, _, hi⟩; exact (hp.α_pos i).ne' hi

/-- Positivity `0 < hp.lcm₂`. -/
lemma lcm₂_pos (hp : PSCParams) : 0 < hp.lcm₂ := by
  refine Nat.pos_of_ne_zero ?_
  rw [lcm₂, ne_eq, Finset.lcm_eq_zero_iff]; rintro ⟨j, _, hj⟩; exact (hp.α'_pos j).ne' hj

/-- Canonical message length `L = lcm (lcm α) (K_c * lcm α')`. -/
def canonicalL (hp : PSCParams) : ℕ := Nat.lcm hp.lcm₁ (hp.toRDCDSParams.K_c * hp.lcm₂)

/-- Positivity `0 < hp.canonicalL`. -/
lemma canonicalL_pos (hp : PSCParams) : 0 < hp.canonicalL :=
  Nat.pos_of_ne_zero <| Nat.lcm_ne_zero hp.lcm₁_pos.ne'
    (Nat.mul_ne_zero hp.toRDCDSParams.Kc_pos.ne' hp.lcm₂_pos.ne')

/-- Divisibility `hp.α i ∣ hp.canonicalL` for every primary block `i`. -/
lemma α_dvd_canonicalL (hp : PSCParams) (i : Fin hp.G₁) : hp.α i ∣ hp.canonicalL :=
  (Finset.dvd_lcm (Finset.mem_univ i)).trans (Nat.dvd_lcm_left _ _)

/-- Divisibility `K_c ∣ hp.canonicalL`. -/
lemma Kc_dvd_canonicalL (hp : PSCParams) : hp.toRDCDSParams.K_c ∣ hp.canonicalL :=
  (Nat.dvd_mul_right _ _).trans (Nat.dvd_lcm_right _ _)

/-- Re-encoded message block length `L' = canonicalL / K_c`. -/
def L' (hp : PSCParams) : ℕ := hp.canonicalL / hp.toRDCDSParams.K_c

/-- Exact factorization `K_c * L' = canonicalL`. -/
lemma Kc_mul_L' (hp : PSCParams) : hp.toRDCDSParams.K_c * hp.L' = hp.canonicalL :=
  Nat.mul_div_cancel' hp.Kc_dvd_canonicalL

/-- Positivity `0 < hp.L'`. -/
lemma L'_pos (hp : PSCParams) : 0 < hp.L' := by
  have h := hp.canonicalL_pos; rw [← hp.Kc_mul_L'] at h; exact Nat.pos_of_mul_pos_left h

/-- Divisibility `hp.α' j ∣ hp.L'` for every secondary block `j`. -/
lemma α'_dvd_L' (hp : PSCParams) (j : Fin hp.G₂) : hp.α' j ∣ hp.L' := by
  have h1 : hp.toRDCDSParams.K_c * hp.lcm₂ ∣ hp.toRDCDSParams.K_c * hp.L' := by
    rw [hp.Kc_mul_L']; exact Nat.dvd_lcm_right _ _
  exact (Finset.dvd_lcm (Finset.mem_univ j)).trans
    ((Nat.mul_dvd_mul_iff_left hp.toRDCDSParams.Kc_pos).mp h1)

/-- Column widths `γ i` of the primary staircase blocks. -/
def γ (hp : PSCParams) (i : Fin hp.G₁) : ℕ := consecγ hp.α₁ hp.canonicalL i.1

/-- Cumulative column widths `λ i = L / α i` of the primary staircase blocks. -/
def lam (hp : PSCParams) (i : Fin hp.G₁) : ℕ := hp.canonicalL / hp.α i

/-- Definitional unfolding of `PSCParams.lam`. -/
lemma lam_def (hp : PSCParams) (i : Fin hp.G₁) : hp.lam i = hp.canonicalL / hp.α i := rfl

/-- Column widths `γ' j` of the re-encoded staircase blocks. -/
def γ' (hp : PSCParams) (j : Fin hp.G₂) : ℕ := consecγ hp.α'₁ hp.L' j.1

/-- Cumulative column widths `λ' j = L' / α' j` of the re-encoded staircase blocks. -/
def lam' (hp : PSCParams) (j : Fin hp.G₂) : ℕ := hp.L' / hp.α' j

/-- Definitional unfolding of `PSCParams.lam'`. -/
lemma lam'_def (hp : PSCParams) (j : Fin hp.G₂) : hp.lam' j = hp.L' / hp.α' j := rfl

/-- Cumulative sum identity `∑ r < i + 1, γ r = λ i`. -/
theorem sum_γ_eq_lam (hp : PSCParams) (i : Fin hp.G₁) :
    ∑ r : Fin (i.1 + 1), hp.γ ⟨r.1, by omega⟩ = hp.lam i :=
  consec_sum_γ_eq_lam hp.α₁ hp.G₁ hp.canonicalL hp.G₁_le_α₁
    (fun k hk ↦ hp.α_dvd_canonicalL ⟨k, hk⟩) i.1 i.2

/-- Block recurrence identity `α (k + 1) * γ (k + 1) = ∑ r < k + 1, γ r`. -/
theorem α_mul_γ_succ (hp : PSCParams) (k : ℕ) (hk : k + 1 < hp.G₁) :
    hp.α ⟨k + 1, hk⟩ * hp.γ ⟨k + 1, hk⟩ = ∑ r : Fin (k + 1), hp.γ ⟨r.1, r.isLt.trans hk⟩ :=
  consec_α_mul_γ_succ hp.α₁ hp.G₁ hp.canonicalL hp.G₁_le_α₁
    (fun i hi ↦ hp.α_dvd_canonicalL ⟨i, hi⟩) k hk

/-- Total primary column count equals `L'`. -/
theorem sum_γ_eq_L' (hp : PSCParams) : ∑ j : Fin hp.G₁, hp.γ j = hp.L' := by
  have hG := hp.G₁_pos
  have h := hp.sum_γ_eq_lam ⟨hp.G₁ - 1, Nat.sub_lt hG Nat.one_pos⟩
  have hsum : ∑ j : Fin hp.G₁, hp.γ j =
      ∑ r : Fin (hp.G₁ - 1 + 1), hp.γ ⟨r.1, Nat.lt_of_lt_of_eq r.isLt (Nat.sub_add_cancel hG)⟩ :=
    Fintype.sum_equiv (finCongr (Nat.sub_add_cancel hG).symm) _ _ (fun _ ↦ rfl)
  have hα_last : hp.α ⟨hp.G₁ - 1, Nat.sub_lt hG Nat.one_pos⟩ = hp.toRDCDSParams.K_c := by
    have := hp.Kc_le_α₁; dsimp [α, G₁]; omega
  rw [hsum, h, lam, hα_last, L']

/-- Cumulative sum identity `∑ r < j + 1, γ' r = λ' j`. -/
theorem sum_γ'_eq_lam' (hp : PSCParams) (j : Fin hp.G₂) :
    ∑ r : Fin (j.1 + 1), hp.γ' ⟨r.1, by omega⟩ = hp.lam' j :=
  consec_sum_γ_eq_lam hp.α'₁ hp.G₂ hp.L' le_rfl (fun k hk ↦ hp.α'_dvd_L' ⟨k, hk⟩) j.1 j.2

/-- Re-encoded block recurrence identity `α' (k + 1) * γ' (k + 1) = ∑ r < k + 1, γ' r`. -/
theorem α'_mul_γ'_succ (hp : PSCParams) (k : ℕ) (hk : k + 1 < hp.G₂) :
    hp.α' ⟨k + 1, hk⟩ * hp.γ' ⟨k + 1, hk⟩ = ∑ r : Fin (k + 1), hp.γ' ⟨r.1, r.isLt.trans hk⟩ :=
  consec_α_mul_γ_succ hp.α'₁ hp.G₂ hp.L' le_rfl (fun i hi ↦ hp.α'_dvd_L' ⟨i, hi⟩) k hk

/-- Total re-encoded column count in each `M'_i` equals `L'`. -/
theorem sum_γ'_eq_L' (hp : PSCParams) : ∑ j : Fin hp.G₂, hp.γ' j = hp.L' := by
  have hG := hp.G₂_pos
  have h := hp.sum_γ'_eq_lam' ⟨hp.G₂ - 1, Nat.sub_lt hG Nat.one_pos⟩
  have hsum : ∑ j : Fin hp.G₂, hp.γ' j =
      ∑ r : Fin (hp.G₂ - 1 + 1), hp.γ' ⟨r.1, Nat.lt_of_lt_of_eq r.isLt (Nat.sub_add_cancel hG)⟩ :=
    Fintype.sum_equiv (finCongr (Nat.sub_add_cancel hG).symm) _ _ (fun _ ↦ rfl)
  have hα'_last : hp.α' ⟨hp.G₂ - 1, Nat.sub_lt hG Nat.one_pos⟩ = 1 := by
    have hpos : 0 < hp.α'₁ := hp.G₂_pos
    dsimp [α', G₂]; omega
  rw [hsum, h, lam', hα'_last, Nat.div_one]

/-- Staircase specification `spec₁` for the primary matrix `M₁`. -/
def spec₁ (hp : PSCParams) : StaircaseSpec where
  R_rows := hp.β ⟨0, hp.G₁_pos⟩; R_thresh := hp.toRDCDSParams.R_r; G := hp.G₁
  L_msg := hp.canonicalL; α := hp.α; γ := hp.γ; β := hp.β
  hG_pos := hp.G₁_pos; hα_pos := hp.α_pos
  hβ_le := fun j ↦ by dsimp [β, α]; omega
  hα_le_β := fun j ↦ Nat.le_add_right _ _
  hblock_zero := by
    have h0 : hp.γ ⟨0, hp.G₁_pos⟩ = hp.canonicalL / hp.α ⟨0, hp.G₁_pos⟩ := by simp [γ, consecγ, α]
    rw [h0]; exact Nat.mul_div_cancel' (hp.α_dvd_canonicalL ⟨0, hp.G₁_pos⟩)
  hblock_succ := hp.α_mul_γ_succ
  hrep_bounds := fun k hk r ↦ by
    have hω := hp.omega_eq; have := hp.hSKc; have := hp.hSRr; have := hp.Kc_le_α₁
    dsimp [β, α, G₁] at hk ⊢; omega

/-- Field projection `spec₁.G = hp.G₁`. -/
lemma spec₁_G (hp : PSCParams) : hp.spec₁.G = hp.G₁ := rfl

/-- Field projection `spec₁.R_thresh = hp.toRDCDSParams.R_r`. -/
lemma spec₁_R_thresh (hp : PSCParams) : hp.spec₁.R_thresh = hp.toRDCDSParams.R_r := rfl

/-- Field projection `spec₁.α i = hp.α i`. -/
lemma spec₁_α (hp : PSCParams) (i : Fin hp.G₁) : hp.spec₁.α i = hp.α i := rfl

/-- First block top height `spec₁.α 0 = hp.α₁`. -/
lemma spec₁_α_zero (hp : PSCParams) : hp.spec₁.α ⟨0, hp.spec₁.hG_pos⟩ = hp.α₁ :=
  Nat.sub_zero hp.α₁

/-- Descending block height identity `spec₁.α j = spec₁.α 0 - j`. -/
lemma spec₁_α_step (hp : PSCParams) (j : Fin hp.spec₁.G) :
    hp.spec₁.α j = hp.spec₁.α ⟨0, hp.spec₁.hG_pos⟩ - j.1 := rfl

/-- Active row count `spec₁.β j = spec₁.α j + Ω`. -/
lemma spec₁_β (hp : PSCParams) (j : Fin hp.spec₁.G) :
    hp.spec₁.β j = hp.spec₁.α j + hp.toRDCDSParams.omega := rfl

/-- Staircase specification `spec₂` for each re-encoded matrix `M'_i`. -/
def spec₂ (hp : PSCParams) : StaircaseSpec where
  R_rows := hp.β' ⟨0, hp.G₂_pos⟩; R_thresh := hp.toRDCDSParams.R_r - hp.toRDCDSParams.S
  G := hp.G₂; L_msg := hp.L'; α := hp.α'; γ := hp.γ'; β := hp.β'
  hG_pos := hp.G₂_pos; hα_pos := hp.α'_pos
  hβ_le := fun j ↦ by dsimp [β', α']; omega
  hα_le_β := fun j ↦ Nat.le_add_right _ _
  hblock_zero := by
    have h0 : hp.γ' ⟨0, hp.G₂_pos⟩ = hp.L' / hp.α' ⟨0, hp.G₂_pos⟩ := by simp [γ', consecγ, α']
    rw [h0]; exact Nat.mul_div_cancel' (hp.α'_dvd_L' ⟨0, hp.G₂_pos⟩)
  hblock_succ := hp.α'_mul_γ'_succ
  hrep_bounds := fun k hk r ↦ by
    have hω := hp.omega_eq; have := hp.hSRr; dsimp [β', α', G₂] at hk ⊢; omega

/-- Field projection `spec₂.G = hp.G₂`. -/
lemma spec₂_G (hp : PSCParams) : hp.spec₂.G = hp.G₂ := rfl

/-- Field projection `spec₂.R_thresh = R_r - S`. -/
lemma spec₂_R_thresh (hp : PSCParams) :
    hp.spec₂.R_thresh = hp.toRDCDSParams.R_r - hp.toRDCDSParams.S := rfl

/-- Field projection `spec₂.α j = hp.α' j`. -/
lemma spec₂_α (hp : PSCParams) (j : Fin hp.G₂) : hp.spec₂.α j = hp.α' j := rfl

/-- First block top height `spec₂.α 0 = hp.α'₁`. -/
lemma spec₂_α_zero (hp : PSCParams) : hp.spec₂.α ⟨0, hp.spec₂.hG_pos⟩ = hp.α'₁ :=
  Nat.sub_zero hp.α'₁

/-- Descending block height identity `spec₂.α k = spec₂.α 0 - k`. -/
lemma spec₂_α_step (hp : PSCParams) (k : Fin hp.spec₂.G) :
    hp.spec₂.α k = hp.spec₂.α ⟨0, hp.spec₂.hG_pos⟩ - k.1 := rfl

/-- Active row count `spec₂.β k = spec₂.α k + Ω`. -/
lemma spec₂_β (hp : PSCParams) (k : Fin hp.spec₂.G) :
    hp.spec₂.β k = hp.spec₂.α k + hp.toRDCDSParams.omega := rfl

end PSCParams

/-- Casts noise matrices for `M₁` to the exact `spec₁` row dimensions. -/
def castNoise₁ (hp : PSCParams) {F : Type*}
    (Z₁ : ∀ j : Fin hp.G₁, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ j)) F) :
    ∀ j : Fin hp.spec₁.G, Matrix (Fin (hp.spec₁.β j - hp.spec₁.α j)) (Fin (hp.spec₁.γ j)) F :=
  fun j ↦ (Z₁ j).submatrix
    (Fin.cast (by dsimp [PSCParams.spec₁, PSCParams.β]; exact Nat.add_sub_cancel_left _ _)) id

/-- Entrywise evaluation of `castNoise₁`. -/
@[simp]
lemma castNoise₁_apply (hp : PSCParams) {F : Type*}
    (Z₁ : ∀ j : Fin hp.G₁, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ j)) F)
    (j : Fin hp.spec₁.G) (r : Fin (hp.spec₁.β j - hp.spec₁.α j)) (c : Fin (hp.spec₁.γ j)) :
    castNoise₁ hp Z₁ j r c =
      Z₁ j (Fin.cast (by rw [hp.spec₁_β j, Nat.add_sub_cancel_left]) r) c := rfl

/-- Additivity of `castNoise₁`. -/
@[simp]
lemma castNoise₁_add (hp : PSCParams) {F : Type*} [Add F]
    (Z₁ Z₁' : ∀ j : Fin hp.G₁, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ j)) F) :
    castNoise₁ hp (Z₁ + Z₁') = castNoise₁ hp Z₁ + castNoise₁ hp Z₁' := rfl

/-- `castNoise₁` maps zero to zero. -/
@[simp]
lemma castNoise₁_zero (hp : PSCParams) {F : Type*} [Zero F] :
    castNoise₁ hp (0 : ∀ j : Fin hp.G₁,
      Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ j)) F) = 0 := by
  ext j r c; rfl

/-- Casts noise matrices for `M'_i` to the exact `spec₂` row dimensions. -/
def castNoise₂ (hp : PSCParams) {F : Type*}
    (Z₂i : ∀ j : Fin hp.G₂, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ' j)) F) :
    ∀ k : Fin hp.spec₂.G, Matrix (Fin (hp.spec₂.β k - hp.spec₂.α k)) (Fin (hp.spec₂.γ k)) F :=
  fun k ↦ (Z₂i k).submatrix
    (Fin.cast (by dsimp [PSCParams.spec₂, PSCParams.β']; exact Nat.add_sub_cancel_left _ _)) id

/-- Entrywise evaluation of `castNoise₂`. -/
@[simp]
lemma castNoise₂_apply (hp : PSCParams) {F : Type*}
    (Z₂i : ∀ j : Fin hp.G₂, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ' j)) F)
    (k : Fin hp.spec₂.G) (r : Fin (hp.spec₂.β k - hp.spec₂.α k)) (c : Fin (hp.spec₂.γ k)) :
    castNoise₂ hp Z₂i k r c =
      Z₂i k (Fin.cast (by rw [hp.spec₂_β k, Nat.add_sub_cancel_left]) r) c := rfl

/-- Additivity of `castNoise₂`. -/
@[simp]
lemma castNoise₂_add (hp : PSCParams) {F : Type*} [Add F]
    (Z₂i Z₂i' : ∀ j : Fin hp.G₂, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ' j)) F) :
    castNoise₂ hp (Z₂i + Z₂i') = castNoise₂ hp Z₂i + castNoise₂ hp Z₂i' := rfl

/-- `castNoise₂` maps zero to zero. -/
@[simp]
lemma castNoise₂_zero (hp : PSCParams) {F : Type*} [Zero F] :
    castNoise₂ hp (0 : ∀ j : Fin hp.G₂,
      Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ' j)) F) = 0 := by
  ext k r c; rfl

/-- Primary staircase matrix `M₁` generated by `PSCGen`. -/
def pscGen₁ (hp : PSCParams) {F : Type*} [Zero F] (W : Fin hp.canonicalL → F)
    (Z₁ : ∀ j : Fin hp.G₁, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ j)) F)
    (j : Fin hp.G₁) : Matrix (Fin hp.spec₁.R_rows) (Fin (hp.γ j)) F :=
  scGen hp.spec₁ W (castNoise₁ hp Z₁) j

/-- Definitional unfolding of `pscGen₁`. -/
lemma pscGen₁_def (hp : PSCParams) {F : Type*} [Zero F] (W : Fin hp.canonicalL → F)
    (Z₁ : ∀ j : Fin hp.G₁, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ j)) F) :
    pscGen₁ hp W Z₁ = scGen hp.spec₁ W (castNoise₁ hp Z₁) := rfl

/-- Row-index bound ensuring `R_r + G₁ - 1 - r + i < hp.spec₁.R_rows` for re-encoded slices. -/
lemma pscGen₁_row_bound (hp : PSCParams) (r : Fin hp.G₁) (i : Fin hp.P) :
    hp.toRDCDSParams.R_r + hp.G₁ - 1 - r.1 + i.1 < hp.spec₁.R_rows := by
  have hω := hp.omega_eq; have := hp.hSKc; have := hp.hSRr; have := hp.Kc_le_α₁
  dsimp [PSCParams.spec₁, PSCParams.β, PSCParams.α, PSCParams.G₁, PSCParams.P] at r i ⊢; omega

/-- Re-encoded message vector `W'_i` fed into block `i : Fin P` of `M₂`. -/
def reencodedMsg (hp : PSCParams) {F : Type*} [Zero F] (W : Fin hp.canonicalL → F)
    (Z₁ : ∀ j : Fin hp.G₁, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ j)) F)
    (i : Fin hp.P) : Fin hp.L' → F := fun idx ↦
  concatVec (fun r : Fin hp.G₁ ↦ fun col ↦
    pscGen₁ hp W Z₁ r ⟨hp.toRDCDSParams.R_r + hp.G₁ - 1 - r.1 + i.1,
      pscGen₁_row_bound hp r i⟩ col)
    (Fin.cast hp.sum_γ_eq_L'.symm idx)

/-- Definitional unfolding of `reencodedMsg`. -/
lemma reencodedMsg_def (hp : PSCParams) {F : Type*} [Zero F] (W : Fin hp.canonicalL → F)
    (Z₁ : ∀ j : Fin hp.G₁, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ j)) F)
    (i : Fin hp.P) (idx : Fin hp.L') :
    reencodedMsg hp W Z₁ i idx = concatVec (fun r : Fin hp.G₁ ↦ fun col ↦
      pscGen₁ hp W Z₁ r ⟨hp.toRDCDSParams.R_r + hp.G₁ - 1 - r.1 + i.1,
        pscGen₁_row_bound hp r i⟩ col) (Fin.cast hp.sum_γ_eq_L'.symm idx) := rfl

/-- Re-encoded staircase blocks `M₂ = [M'₁, ..., M'_P]` generated by `PSCGen`. -/
def pscGen₂ (hp : PSCParams) {F : Type*} [Zero F] (W : Fin hp.canonicalL → F)
    (Z₁ : ∀ j : Fin hp.G₁, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ j)) F)
    (Z₂ : Fin hp.P → ∀ j : Fin hp.G₂, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ' j)) F)
    (i : Fin hp.P) (j : Fin hp.G₂) : Matrix (Fin hp.spec₂.R_rows) (Fin (hp.γ' j)) F :=
  scGen hp.spec₂ (reencodedMsg hp W Z₁ i) (castNoise₂ hp (Z₂ i)) j

/-- Definitional unfolding of `pscGen₂`. -/
lemma pscGen₂_def (hp : PSCParams) {F : Type*} [Zero F] (W : Fin hp.canonicalL → F)
    (Z₁ : ∀ j : Fin hp.G₁, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ j)) F)
    (Z₂ : Fin hp.P → ∀ j : Fin hp.G₂, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ' j)) F)
    (i : Fin hp.P) :
    pscGen₂ hp W Z₁ Z₂ i = scGen hp.spec₂ (reencodedMsg hp W Z₁ i) (castNoise₂ hp (Z₂ i)) := rfl

/-- Partially storage-constrained staircase generator `PSCGen`, returning `(M₁, M₂)`. -/
def pscGen (hp : PSCParams) {F : Type*} [Zero F] (W : Fin hp.canonicalL → F)
    (Z₁ : ∀ j : Fin hp.G₁, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ j)) F)
    (Z₂ : Fin hp.P → ∀ j : Fin hp.G₂, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ' j)) F) :
    (∀ j : Fin hp.G₁, Matrix (Fin hp.spec₁.R_rows) (Fin (hp.γ j)) F) ×
      (Fin hp.P → ∀ j : Fin hp.G₂, Matrix (Fin hp.spec₂.R_rows) (Fin (hp.γ' j)) F) :=
  (pscGen₁ hp W Z₁, pscGen₂ hp W Z₁ Z₂)

/-- Definitional unfolding of `pscGen`. -/
lemma pscGen_def (hp : PSCParams) {F : Type*} [Zero F] (W : Fin hp.canonicalL → F)
    (Z₁ : ∀ j : Fin hp.G₁, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ j)) F)
    (Z₂ : Fin hp.P → ∀ j : Fin hp.G₂, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ' j)) F) :
    pscGen hp W Z₁ Z₂ = (pscGen₁ hp W Z₁, pscGen₂ hp W Z₁ Z₂) := rfl

/-- Additivity of `pscGen₁`. -/
theorem pscGen₁_add (hp : PSCParams) {F : Type*} [AddCommGroup F]
    (W₁ W₂ : Fin hp.canonicalL → F)
    (Z₁ Z₁' : ∀ j : Fin hp.G₁, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ j)) F) :
    pscGen₁ hp (W₁ + W₂) (Z₁ + Z₁') = pscGen₁ hp W₁ Z₁ + pscGen₁ hp W₂ Z₁' := by
  ext j row col
  let j' : Fin hp.spec₁.G := j
  let W₁' : Fin hp.spec₁.L_msg → F := W₁; let W₂' : Fin hp.spec₁.L_msg → F := W₂
  change scGen hp.spec₁ (W₁' + W₂') (castNoise₁ hp (Z₁ + Z₁')) j' row col =
    (scGen hp.spec₁ W₁' (castNoise₁ hp Z₁) j' + scGen hp.spec₁ W₂' (castNoise₁ hp Z₁') j') row col
  rw [castNoise₁_add, scGen_add]

/-- Additivity of `pscGen₂`. -/
theorem pscGen₂_add (hp : PSCParams) {F : Type*} [AddCommGroup F]
    (W₁ W₂ : Fin hp.canonicalL → F)
    (Z₁ Z₁' : ∀ j : Fin hp.G₁, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ j)) F)
    (Z₂ Z₂' : Fin hp.P → ∀ j : Fin hp.G₂,
      Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ' j)) F) :
    pscGen₂ hp (W₁ + W₂) (Z₁ + Z₁') (Z₂ + Z₂') =
      pscGen₂ hp W₁ Z₁ Z₂ + pscGen₂ hp W₂ Z₁' Z₂' := by
  ext i j row col
  let j' : Fin hp.spec₂.G := j
  let W₁' : Fin hp.spec₂.L_msg → F := reencodedMsg hp W₁ Z₁ i
  let W₂' : Fin hp.spec₂.L_msg → F := reencodedMsg hp W₂ Z₁' i
  have hW : reencodedMsg hp (W₁ + W₂) (Z₁ + Z₁') i = W₁' + W₂' := by
    ext idx; dsimp [reencodedMsg, W₁', W₂']; rw [pscGen₁_add]; rfl
  change scGen hp.spec₂ (reencodedMsg hp (W₁ + W₂) (Z₁ + Z₁') i) (castNoise₂ hp ((Z₂ + Z₂') i))
      j' row col =
    (scGen hp.spec₂ W₁' (castNoise₂ hp (Z₂ i)) j' +
      scGen hp.spec₂ W₂' (castNoise₂ hp (Z₂' i)) j') row col
  rw [hW, Pi.add_apply, castNoise₂_add, scGen_add]

/-- Additivity of `pscGen`. -/
theorem pscGen_add (hp : PSCParams) {F : Type*} [AddCommGroup F]
    (W₁ W₂ : Fin hp.canonicalL → F)
    (Z₁ Z₁' : ∀ j : Fin hp.G₁, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ j)) F)
    (Z₂ Z₂' : Fin hp.P → ∀ j : Fin hp.G₂,
      Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ' j)) F) :
    pscGen hp (W₁ + W₂) (Z₁ + Z₁') (Z₂ + Z₂') =
      pscGen hp W₁ Z₁ Z₂ + pscGen hp W₂ Z₁' Z₂' :=
  Prod.ext (pscGen₁_add hp W₁ W₂ Z₁ Z₁') (pscGen₂_add hp W₁ W₂ Z₁ Z₁' Z₂ Z₂')

/-- `pscGen` maps zero inputs `(0, 0, 0)` to `(0, 0)`. -/
theorem pscGen_zero (hp : PSCParams) {F : Type*} [Zero F] :
    pscGen hp (0 : Fin hp.canonicalL → F) 0 0 = 0 := by
  have hM₁ : pscGen₁ hp (0 : Fin hp.canonicalL → F) 0 = 0 := by
    funext j
    have hj := congrFun (pscGen₁_def hp (0 : Fin hp.canonicalL → F) 0) j
    rw [hj, castNoise₁_zero]
    exact scGen_zero hp.spec₁ j
  rw [pscGen_def]
  refine Prod.ext hM₁ ?_
  funext i j
  have hW : reencodedMsg hp (0 : Fin hp.canonicalL → F) 0 i = (0 : Fin hp.spec₂.L_msg → F) := by
    funext idx; rw [reencodedMsg_def, hM₁]
    have h0 : (fun r : Fin hp.G₁ ↦ fun col : Fin (hp.γ r) ↦
        (0 : ∀ j : Fin hp.G₁, Matrix (Fin hp.spec₁.R_rows) (Fin (hp.γ j)) F) r
          ⟨hp.toRDCDSParams.R_r + hp.G₁ - 1 - r.1 + i.1, pscGen₁_row_bound hp r i⟩ col) = 0 := rfl
    rw [h0, concatVec_zero]; rfl
  have hij := congrFun (pscGen₂_def hp (0 : Fin hp.canonicalL → F) 0 0 i) j
  dsimp only
  rw [hij, hW, Pi.zero_apply, castNoise₂_zero]
  exact scGen_zero hp.spec₂ j

/-- Case 1 Read Decoding Theorem (`D.card + Ω + K_c ≤ N`). -/
theorem pscGen_decode_case1 (hp : PSCParams) {B : ℕ} {F : Type*} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (D : Finset (Fin hp.toRDCDSParams.N))
    (hD : D.card + hp.toRDCDSParams.omega + hp.toRDCDSParams.K_c ≤ hp.toRDCDSParams.N) :
    let Avail : Finset (Fin hp.toRDCDSParams.N) := Finset.univ \ D
    let C₁ : Matrix (Fin hp.toRDCDSParams.N) (Fin hp.spec₁.R_rows) F :=
      (cauchyC cn).submatrix id (Fin.castLE hB)
    let J : ℕ := hp.α₁ - (hp.toRDCDSParams.N - hp.toRDCDSParams.omega) + D.card + 1
    ∃ hJ : J ≤ hp.G₁, ∃ dec : (∀ j : Fin J,
        Matrix (Fin Avail.card) (Fin (hp.γ ⟨j.1, j.2.trans_le hJ⟩)) F) → Fin hp.canonicalL → F,
      ∀ (W : Fin hp.canonicalL → F)
        (Z₁ : ∀ j : Fin hp.G₁, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ j)) F),
        dec (fun j : Fin J ↦ (C₁.submatrix (Avail.orderEmbOfFin rfl) id) *
          pscGen₁ hp W Z₁ ⟨j.1, j.2.trans_le hJ⟩) = W := by
  intro Avail C₁ J
  have hω := hp.omega_eq; have hSKc := hp.hSKc; have hSRr := hp.hSRr
  have h1 := hp.N_sub_omega_le_α₁; have h2 := hp.Kc_le_α₁
  have hAvail_card : Avail.card = hp.toRDCDSParams.N - D.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]
  have hJ_pos : 0 < J := Nat.succ_pos _
  have hJ_le : J ≤ hp.G₁ := by dsimp [J, PSCParams.G₁]; omega
  have hK_bound : ∀ j : Fin J,
      hp.spec₁.R_thresh + (J - 1 - j.1) + 0 ≤ hp.spec₁.β ⟨j.1, j.2.trans_le hJ_le⟩ := by
    intro j; dsimp [J, PSCParams.spec₁, PSCParams.β, PSCParams.α]; omega
  have hUnknown_card : ∀ j : Fin J,
      hp.spec₁.β ⟨j.1, j.2.trans_le hJ_le⟩ - (J - 1 - j.1 + 0) = Avail.card := by
    intro j; rw [hAvail_card]; dsimp [J, PSCParams.spec₁, PSCParams.β, PSCParams.α]; omega
  refine ⟨hJ_le, fun Y ↦ scDecode hp.spec₁ C₁ Avail J 0 hJ_pos hJ_le hUnknown_card hK_bound Y
    (fun _ i ↦ Fin.elim0 i), ?_⟩
  intro W Z₁
  exact scGen_decode hp.spec₁ C₁ (fun hr hc ↦ isUnit_cauchyC_castLE_submatrix cn hB hr hc)
    Avail J 0 hJ_pos hJ_le hUnknown_card hK_bound W _ _
    (fun _ i ↦ Fin.elim0 i) (fun _ ↦ rfl) (fun _ i ↦ Fin.elim0 i)

private lemma card_uncon_sdiff {N S : ℕ} (hSN : S ≤ N) (D : Finset (Fin N)) :
    let S_uncon := Finset.univ.filter fun n : Fin N ↦ S ≤ n.1
    let D₁ := D.filter fun n : Fin N ↦ S ≤ n.1
    (S_uncon \ D).card = N - S - D₁.card := by
  intro S_uncon D₁
  have hSuncon_card : S_uncon.card = N - S := by
    rw [← Fintype.card_fin (N - S), ← Finset.card_univ]
    refine (Finset.card_bij (fun (t : Fin (N - S)) _ ↦ (⟨S + t.1, by omega⟩ : Fin N))
      (fun t _ ↦ by simp only [S_uncon, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun t₁ _ t₂ _ h ↦ by have hv := congrArg Fin.val h; exact Fin.ext (by dsimp at hv; omega))
      (fun r hr ↦ ?_)).symm
    simp only [S_uncon, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact ⟨⟨r.1 - S, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  have hD₁_sub : D₁ ⊆ S_uncon := fun r hr ↦ by
    simp only [D₁, S_uncon, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr.2
  have hAvail₁_eq : S_uncon \ D = S_uncon \ D₁ := by
    ext r; simp only [D₁, S_uncon, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and]; tauto
  rw [hAvail₁_eq, Finset.card_sdiff_of_subset hD₁_sub, hSuncon_card]

/-- Case 2 Read Decoding Theorem (`N < D.card + Ω + K_c` and `D.card ≤ N - R_r`). -/
theorem pscGen_decode_case2 (hp : PSCParams) {B : ℕ} {F : Type*} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.spec₁.R_rows ≤ B)
    (D : Finset (Fin hp.toRDCDSParams.N))
    (hD_gt : hp.toRDCDSParams.N < D.card + hp.toRDCDSParams.omega + hp.toRDCDSParams.K_c)
    (hD_le : D.card ≤ hp.toRDCDSParams.N - hp.toRDCDSParams.R_r) :
    let Avail : Finset (Fin hp.toRDCDSParams.N) := Finset.univ \ D
    let Avail₁ : Finset (Fin hp.toRDCDSParams.N) :=
      (Finset.univ.filter fun n : Fin hp.toRDCDSParams.N ↦ hp.toRDCDSParams.S ≤ n.1) \ D
    let D₁ : Finset (Fin hp.toRDCDSParams.N) :=
      D.filter fun n : Fin hp.toRDCDSParams.N ↦ hp.toRDCDSParams.S ≤ n.1
    let C₁ : Matrix (Fin hp.toRDCDSParams.N) (Fin hp.spec₁.R_rows) F :=
      (cauchyC cn).submatrix id (Fin.castLE hB)
    let C₂ : Matrix (Fin hp.toRDCDSParams.N) (Fin hp.spec₂.R_rows) F :=
      (cauchyC cn).submatrix id (Fin.castLE (hp.β'_zero_le_β_zero.trans hB))
    let J₁ : ℕ := D.card + hp.toRDCDSParams.omega + hp.toRDCDSParams.K_c - hp.toRDCDSParams.N
    let J₂ : ℕ := hp.α'₁ - (hp.toRDCDSParams.N - hp.toRDCDSParams.S - hp.toRDCDSParams.omega) +
      D₁.card + 1
    ∃ (hJ₁ : J₁ ≤ hp.P) (hJ₂ : J₂ ≤ hp.G₂), ∃ dec :
      (∀ j : Fin hp.G₁, Matrix (Fin Avail.card) (Fin (hp.γ j)) F) →
      (Fin J₁ → ∀ k : Fin J₂,
        Matrix (Fin Avail₁.card) (Fin (hp.γ' ⟨k.1, k.2.trans_le hJ₂⟩)) F) →
      Fin hp.canonicalL → F,
      ∀ (W : Fin hp.canonicalL → F)
        (Z₁ : ∀ j : Fin hp.G₁, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ j)) F)
        (Z₂ : Fin hp.P → ∀ k : Fin hp.G₂, Matrix (Fin hp.toRDCDSParams.omega) (Fin (hp.γ' k)) F),
        dec
          (fun j : Fin hp.G₁ ↦ (C₁.submatrix (Avail.orderEmbOfFin rfl) id) * pscGen₁ hp W Z₁ j)
          (fun i : Fin J₁ ↦ fun k : Fin J₂ ↦
            (C₂.submatrix (Avail₁.orderEmbOfFin rfl) id) *
              pscGen₂ hp W Z₁ Z₂ ⟨i.1, i.2.trans_le hJ₁⟩ ⟨k.1, k.2.trans_le hJ₂⟩) = W := by
  intro Avail Avail₁ D₁ C₁ C₂ J₁ J₂
  have hω := hp.omega_eq; have hSKc := hp.hSKc; have hSRr := hp.hSRr
  have hRrN := hp.toRDCDSParams.hRr_le; have hSN := hp.toRDCDSParams.hS_le
  have hKc_le := hp.Kc_le_α₁; have hα'₁_le := hp.N_sub_S_sub_omega_le_α'₁
  have hAvail_card : Avail.card = hp.toRDCDSParams.N - D.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]
  have hAvail₁_card : Avail₁.card = hp.toRDCDSParams.N - hp.toRDCDSParams.S - D₁.card :=
    card_uncon_sdiff hSN D
  have hD₁_le : D₁.card ≤ D.card := Finset.card_filter_le _ _
  have hJ₁_le : J₁ ≤ hp.P := by dsimp [J₁, PSCParams.P]; omega
  have hJ₂_pos : 0 < J₂ := Nat.succ_pos _
  have hJ₂_le : J₂ ≤ hp.G₂ := by dsimp [J₂, PSCParams.G₂]; omega
  have hK₂_bound : ∀ k : Fin J₂,
      hp.spec₂.R_thresh + (J₂ - 1 - k.1) + 0 ≤ hp.spec₂.β ⟨k.1, k.2.trans_le hJ₂_le⟩ := by
    intro k; dsimp [J₂, PSCParams.spec₂, PSCParams.β', PSCParams.α']; omega
  have hUnk₂_card : ∀ k : Fin J₂,
      hp.spec₂.β ⟨k.1, k.2.trans_le hJ₂_le⟩ - (J₂ - 1 - k.1 + 0) = Avail₁.card := by
    intro k; rw [hAvail₁_card]; dsimp [J₂, PSCParams.spec₂, PSCParams.β', PSCParams.α']; omega
  have hK₁_bound : ∀ j : Fin hp.G₁,
      hp.spec₁.R_thresh + (hp.G₁ - 1 - j.1) + J₁ ≤ hp.spec₁.β j := by
    intro j; dsimp [J₁, PSCParams.spec₁, PSCParams.β, PSCParams.α, PSCParams.G₁]; omega
  have hUnk₁_card : ∀ j : Fin hp.G₁,
      hp.spec₁.β j - (hp.G₁ - 1 - j.1 + J₁) = Avail.card := by
    intro j; rw [hAvail_card]
    dsimp [J₁, PSCParams.spec₁, PSCParams.β, PSCParams.α, PSCParams.G₁]; omega
  let decW' : (Fin J₁ → ∀ k : Fin J₂,
      Matrix (Fin Avail₁.card) (Fin (hp.γ' ⟨k.1, k.2.trans_le hJ₂_le⟩)) F) →
      Fin J₁ → Fin hp.L' → F :=
    fun Y₂ i ↦ scDecode hp.spec₂ C₂ Avail₁ J₂ 0 hJ₂_pos hJ₂_le hUnk₂_card hK₂_bound (Y₂ i)
      (fun _ s ↦ Fin.elim0 s)
  let dec : (∀ j : Fin hp.G₁, Matrix (Fin Avail.card) (Fin (hp.γ j)) F) →
      (Fin J₁ → ∀ k : Fin J₂,
        Matrix (Fin Avail₁.card) (Fin (hp.γ' ⟨k.1, k.2.trans_le hJ₂_le⟩)) F) →
      Fin hp.canonicalL → F := fun Y₁ Y₂ ↦
    scDecode hp.spec₁ C₁ Avail hp.G₁ J₁ hp.G₁_pos le_rfl hUnk₁_card hK₁_bound Y₁
      (fun j s ↦ extractVec (fun idx ↦ decW' Y₂ s (Fin.cast hp.sum_γ_eq_L' idx)) j)
  refine ⟨hJ₁_le, hJ₂_le, dec, ?_⟩
  intro W Z₁ Z₂
  have hW'_eq : ∀ i : Fin J₁,
      decW' (fun i' k ↦ (C₂.submatrix (Avail₁.orderEmbOfFin rfl) id) *
        pscGen₂ hp W Z₁ Z₂ ⟨i'.1, i'.2.trans_le hJ₁_le⟩ ⟨k.1, k.2.trans_le hJ₂_le⟩) i =
      reencodedMsg hp W Z₁ ⟨i.1, i.2.trans_le hJ₁_le⟩ := fun i ↦
    scGen_decode hp.spec₂ C₂
      (fun hr hc ↦ isUnit_cauchyC_castLE_submatrix cn (hp.β'_zero_le_β_zero.trans hB) hr hc)
      Avail₁ J₂ 0 hJ₂_pos hJ₂_le hUnk₂_card hK₂_bound _ _ _
      (fun _ s ↦ Fin.elim0 s) (fun _ ↦ rfl) (fun _ s ↦ Fin.elim0 s)
  have hext : ∀ (j : Fin hp.G₁) (s : Fin J₁),
      extractVec (fun idx ↦ decW' (fun i' k ↦ (C₂.submatrix (Avail₁.orderEmbOfFin rfl) id) *
        pscGen₂ hp W Z₁ Z₂ ⟨i'.1, i'.2.trans_le hJ₁_le⟩ ⟨k.1, k.2.trans_le hJ₂_le⟩) s
        (Fin.cast hp.sum_γ_eq_L' idx)) j =
      fun col ↦ pscGen₁ hp W Z₁ j ⟨hp.spec₁.R_thresh + (hp.G₁ - 1 - j.1) + s.1,
        lt_of_lt_of_le (by have := hK₁_bound j; omega) (hp.spec₁.hβ_le j)⟩ col := by
    intro j s; rw [hW'_eq s]
    have hcast : (fun idx : Fin (∑ r : Fin hp.G₁, hp.γ r) ↦
        reencodedMsg hp W Z₁ ⟨s.1, s.2.trans_le hJ₁_le⟩ (Fin.cast hp.sum_γ_eq_L' idx)) =
        concatVec (fun r : Fin hp.G₁ ↦ fun col ↦
          pscGen₁ hp W Z₁ r ⟨hp.toRDCDSParams.R_r + hp.G₁ - 1 - r.1 + s.1,
            pscGen₁_row_bound hp r ⟨s.1, s.2.trans_le hJ₁_le⟩⟩ col) := by
      ext idx; dsimp [reencodedMsg]
    rw [hcast, extractVec_concatVec]
    ext col; congr 1; exact Fin.ext (by dsimp [PSCParams.spec₁]; omega)
  exact scGen_decode hp.spec₁ C₁ (fun hr hc ↦ isUnit_cauchyC_castLE_submatrix cn hB hr hc)
    Avail hp.G₁ J₁ hp.G₁_pos le_rfl hUnk₁_card hK₁_bound W _ _ _ (fun _ ↦ rfl) hext

/-- Parameters for the homogeneous storage-constrained staircase scheme (`K_c ≤ S`, `K_c ≤ R_r`).
-/
structure HomParams where
  /-- Underlying RDCDS parameters. -/
  toRDCDSParams : RDCDSParams
  /-- Homogeneous regime: `K_c ≤ S`. -/
  hKcS : toRDCDSParams.K_c ≤ toRDCDSParams.S
  /-- Recoverability requirement: `K_c ≤ R_r`. -/
  hKcRr : toRDCDSParams.K_c ≤ toRDCDSParams.R_r

namespace HomParams

/-- In the homogeneous regime `K_c ≤ S`, `omega = R_r - K_c`. -/
lemma omega_eq (hp : HomParams) :
    hp.toRDCDSParams.omega = hp.toRDCDSParams.R_r - hp.toRDCDSParams.K_c :=
  hp.toRDCDSParams.omega_eq_of_ge hp.hKcS

/-- Repaired first block height `α₁ = max K_c (max (N - Ω) R_r)` for `HomParams`. -/
def α₁ (hp : HomParams) : ℕ :=
  let p := hp.toRDCDSParams; max p.K_c (max (p.N - p.omega) p.R_r)

/-- Bound `K_c ≤ α₁` for `HomParams`. -/
lemma Kc_le_α₁ (hp : HomParams) : hp.toRDCDSParams.K_c ≤ hp.α₁ := le_max_left _ _

/-- Bound `N - Ω ≤ α₁` for `HomParams`. -/
lemma N_sub_omega_le_α₁ (hp : HomParams) :
    hp.toRDCDSParams.N - hp.toRDCDSParams.omega ≤ hp.α₁ :=
  le_trans (le_max_left _ _) (le_max_right _ _)

/-- Bound `R_r ≤ α₁` for `HomParams`. -/
lemma Rr_le_α₁ (hp : HomParams) : hp.toRDCDSParams.R_r ≤ hp.α₁ :=
  le_trans (le_max_right _ _) (le_max_right _ _)

/-- Number of blocks `G₁ = α₁ - K_c + 1` in the homogeneous staircase scheme. -/
def G₁ (hp : HomParams) : ℕ := hp.α₁ - hp.toRDCDSParams.K_c + 1

/-- Definitional unfolding of `HomParams.G₁`. -/
lemma G₁_def (hp : HomParams) : hp.G₁ = hp.α₁ - hp.toRDCDSParams.K_c + 1 := rfl

/-- Positivity `0 < hp.G₁` for `HomParams`. -/
lemma G₁_pos (hp : HomParams) : 0 < hp.G₁ := Nat.succ_pos _

/-- Bound `hp.G₁ ≤ hp.α₁` for `HomParams`. -/
lemma G₁_le_α₁ (hp : HomParams) : hp.G₁ ≤ hp.α₁ := by
  have := hp.toRDCDSParams.Kc_pos; have := hp.Kc_le_α₁; dsimp [G₁]; omega

/-- Top row count `α i = α₁ - i` for block `i : Fin G₁`. -/
def α (hp : HomParams) (i : Fin hp.G₁) : ℕ := hp.α₁ - i.1

/-- Definitional unfolding of `HomParams.α`. -/
lemma α_def (hp : HomParams) (i : Fin hp.G₁) : hp.α i = hp.α₁ - i.1 := rfl

/-- Positivity `0 < hp.α i` for every homogeneous block `i`. -/
lemma α_pos (hp : HomParams) (i : Fin hp.G₁) : 0 < hp.α i := by
  have := hp.toRDCDSParams.Kc_pos; have := hp.Kc_le_α₁; have hi := i.2; dsimp [α, G₁] at *; omega

/-- Active row count `β i = α i + Ω` for block `i : Fin G₁`. -/
def β (hp : HomParams) (i : Fin hp.G₁) : ℕ := hp.α i + hp.toRDCDSParams.omega

/-- Definitional unfolding of `HomParams.β`. -/
lemma β_def (hp : HomParams) (i : Fin hp.G₁) : hp.β i = hp.α i + hp.toRDCDSParams.omega := rfl

/-- Least common multiple of block heights `(α i)_{i ∈ Fin G₁}`. -/
def canonicalL (hp : HomParams) : ℕ := Finset.univ.lcm hp.α

/-- Positivity `0 < hp.canonicalL` for `HomParams`. -/
lemma canonicalL_pos (hp : HomParams) : 0 < hp.canonicalL := by
  refine Nat.pos_of_ne_zero ?_
  rw [canonicalL, ne_eq, Finset.lcm_eq_zero_iff]; rintro ⟨i, _, hi⟩; exact (hp.α_pos i).ne' hi

/-- Divisibility `hp.α i ∣ hp.canonicalL` for every homogeneous block `i`. -/
lemma α_dvd_canonicalL (hp : HomParams) (i : Fin hp.G₁) : hp.α i ∣ hp.canonicalL :=
  Finset.dvd_lcm (Finset.mem_univ i)

/-- Column widths `γ i` of the homogeneous staircase blocks. -/
def γ (hp : HomParams) (i : Fin hp.G₁) : ℕ := consecγ hp.α₁ hp.canonicalL i.1

/-- Cumulative column widths `λ i = L / α i`. -/
def lam (hp : HomParams) (i : Fin hp.G₁) : ℕ := hp.canonicalL / hp.α i

/-- Definitional unfolding of `HomParams.lam`. -/
lemma lam_def (hp : HomParams) (i : Fin hp.G₁) : hp.lam i = hp.canonicalL / hp.α i := rfl

/-- Cumulative sum identity `∑ r < i + 1, γ r = λ i` for `HomParams`. -/
theorem sum_γ_eq_lam (hp : HomParams) (i : Fin hp.G₁) :
    ∑ r : Fin (i.1 + 1), hp.γ ⟨r.1, by omega⟩ = hp.lam i :=
  consec_sum_γ_eq_lam hp.α₁ hp.G₁ hp.canonicalL hp.G₁_le_α₁
    (fun k hk ↦ hp.α_dvd_canonicalL ⟨k, hk⟩) i.1 i.2

/-- Block recurrence identity for `HomParams`. -/
theorem α_mul_γ_succ (hp : HomParams) (k : ℕ) (hk : k + 1 < hp.G₁) :
    hp.α ⟨k + 1, hk⟩ * hp.γ ⟨k + 1, hk⟩ = ∑ r : Fin (k + 1), hp.γ ⟨r.1, r.isLt.trans hk⟩ :=
  consec_α_mul_γ_succ hp.α₁ hp.G₁ hp.canonicalL hp.G₁_le_α₁
    (fun i hi ↦ hp.α_dvd_canonicalL ⟨i, hi⟩) k hk

/-- Staircase specification `specHom` for the homogeneous scheme (`S ≥ K_c`). -/
def specHom (hp : HomParams) : StaircaseSpec where
  R_rows := hp.β ⟨0, hp.G₁_pos⟩; R_thresh := hp.toRDCDSParams.R_r; G := hp.G₁
  L_msg := hp.canonicalL; α := hp.α; γ := hp.γ; β := hp.β
  hG_pos := hp.G₁_pos; hα_pos := hp.α_pos
  hβ_le := fun j ↦ by dsimp [β, α]; omega
  hα_le_β := fun j ↦ Nat.le_add_right _ _
  hblock_zero := by
    have h0 : hp.γ ⟨0, hp.G₁_pos⟩ = hp.canonicalL / hp.α ⟨0, hp.G₁_pos⟩ := by simp [γ, consecγ, α]
    rw [h0]; exact Nat.mul_div_cancel' (hp.α_dvd_canonicalL ⟨0, hp.G₁_pos⟩)
  hblock_succ := hp.α_mul_γ_succ
  hrep_bounds := fun k hk r ↦ by
    have hω := hp.omega_eq; have := hp.hKcRr; have := hp.Kc_le_α₁
    dsimp [β, α, G₁] at hk ⊢; omega

/-- Field projection `specHom.G = hp.G₁`. -/
lemma specHom_G (hp : HomParams) : hp.specHom.G = hp.G₁ := rfl

/-- Field projection `specHom.R_thresh = hp.toRDCDSParams.R_r`. -/
lemma specHom_R_thresh (hp : HomParams) : hp.specHom.R_thresh = hp.toRDCDSParams.R_r := rfl

/-- Field projection `specHom.α i = hp.α i`. -/
lemma specHom_α (hp : HomParams) (i : Fin hp.G₁) : hp.specHom.α i = hp.α i := rfl

/-- First block top height `specHom.α 0 = hp.α₁`. -/
lemma specHom_α_zero (hp : HomParams) : hp.specHom.α ⟨0, hp.specHom.hG_pos⟩ = hp.α₁ :=
  Nat.sub_zero hp.α₁

/-- Descending block height identity `specHom.α j = specHom.α 0 - j`. -/
lemma specHom_α_step (hp : HomParams) (j : Fin hp.specHom.G) :
    hp.specHom.α j = hp.specHom.α ⟨0, hp.specHom.hG_pos⟩ - j.1 := rfl

/-- Active row count `specHom.β j = specHom.α j + Ω`. -/
lemma specHom_β (hp : HomParams) (j : Fin hp.specHom.G) :
    hp.specHom.β j = hp.specHom.α j + hp.toRDCDSParams.omega := rfl

end HomParams

/-- Homogeneous Read Decoding Theorem (`K_c ≤ S`). -/
theorem hom_decode (hp : HomParams) {B : ℕ} {F : Type*} [Field F]
    (cn : CauchyNodes hp.toRDCDSParams.N B F) (hB : hp.specHom.R_rows ≤ B)
    (D : Finset (Fin hp.toRDCDSParams.N))
    (hD : D.card ≤ hp.toRDCDSParams.N - hp.toRDCDSParams.R_r) :
    let Avail : Finset (Fin hp.toRDCDSParams.N) := Finset.univ \ D
    let C : Matrix (Fin hp.toRDCDSParams.N) (Fin hp.specHom.R_rows) F :=
      (cauchyC cn).submatrix id (Fin.castLE hB)
    let J : ℕ := hp.α₁ - (hp.toRDCDSParams.N - hp.toRDCDSParams.omega) + D.card + 1
    ∃ hJ : J ≤ hp.G₁, ∃ dec : (∀ j : Fin J,
        Matrix (Fin Avail.card) (Fin (hp.γ ⟨j.1, j.2.trans_le hJ⟩)) F) → Fin hp.canonicalL → F,
      ∀ (W : Fin hp.canonicalL → F)
        (Z : ∀ j : Fin hp.G₁, Matrix (Fin (hp.specHom.β j - hp.specHom.α j)) (Fin (hp.γ j)) F),
        dec (fun j : Fin J ↦ (C.submatrix (Avail.orderEmbOfFin rfl) id) *
          scGen hp.specHom W Z ⟨j.1, j.2.trans_le hJ⟩) = W := by
  intro Avail C J
  have hω := hp.omega_eq; have hKcRr := hp.hKcRr; have hRrN := hp.toRDCDSParams.hRr_le
  have h1 := hp.N_sub_omega_le_α₁; have h2 := hp.Kc_le_α₁
  have hAvail_card : Avail.card = hp.toRDCDSParams.N - D.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]
  have hJ_pos : 0 < J := Nat.succ_pos _
  have hJ_le : J ≤ hp.G₁ := by dsimp [J, HomParams.G₁]; omega
  have hK_bound : ∀ j : Fin J,
      hp.specHom.R_thresh + (J - 1 - j.1) + 0 ≤ hp.specHom.β ⟨j.1, j.2.trans_le hJ_le⟩ := by
    intro j; dsimp [J, HomParams.specHom, HomParams.β, HomParams.α]; omega
  have hUnknown_card : ∀ j : Fin J,
      hp.specHom.β ⟨j.1, j.2.trans_le hJ_le⟩ - (J - 1 - j.1 + 0) = Avail.card := by
    intro j; rw [hAvail_card]; dsimp [J, HomParams.specHom, HomParams.β, HomParams.α]; omega
  refine ⟨hJ_le, fun Y ↦ scDecode hp.specHom C Avail J 0 hJ_pos hJ_le hUnknown_card hK_bound Y
    (fun _ i ↦ Fin.elim0 i), ?_⟩
  intro W Z
  exact scGen_decode hp.specHom C (fun hr hc ↦ isUnit_cauchyC_castLE_submatrix cn hB hr hc)
    Avail J 0 hJ_pos hJ_le hUnknown_card hK_bound W Z _
    (fun _ i ↦ Fin.elim0 i) (fun _ ↦ rfl) (fun _ i ↦ Fin.elim0 i)

/-- Motivating example RDCDS parameter specialization `(N, R_r, K_c, S) = (7, 5, 6, 2)`. -/
def motExPSC : PSCParams :=
  ⟨⟨7, 6, 5, 2, 36, by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide⟩

/-- Server count `N = 7` of `motExPSC`. -/
lemma motExPSC_N : motExPSC.toRDCDSParams.N = 7 := rfl

/-- Storage parameter `K_c = 6` of `motExPSC`. -/
lemma motExPSC_Kc : motExPSC.toRDCDSParams.K_c = 6 := rfl

/-- Recovery threshold `R_r = 5` of `motExPSC`. -/
lemma motExPSC_Rr : motExPSC.toRDCDSParams.R_r = 5 := rfl

/-- Constrained server count `S = 2` of `motExPSC`. -/
lemma motExPSC_S : motExPSC.toRDCDSParams.S = 2 := rfl

/-- Message length `L = 36` of `motExPSC`. -/
lemma motExPSC_L : motExPSC.toRDCDSParams.L = 36 := rfl

/-- Motivating example benchmark check: `(N, R_r, K_c, S) = (7, 5, 6, 2)`. -/
theorem motivating_example_params :
    motExPSC.toRDCDSParams.omega = 2 ∧ motExPSC.α₁ = 6 ∧ motExPSC.G₁ = 1 ∧ motExPSC.P = 3 ∧
      motExPSC.α'₁ = 3 ∧ motExPSC.G₂ = 3 ∧ motExPSC.canonicalL = 36 ∧ motExPSC.L' = 6 ∧
      motExPSC.γ ⟨0, motExPSC.G₁_pos⟩ = 6 ∧
      (∀ j : Fin 3, motExPSC.γ' (Fin.cast (by decide : 3 = motExPSC.G₂) j) = ![2, 1, 3] j) := by
  decide

/-- Counterexample parameter tuple `(N, R_r, S, K_c) = (8, 7, 3, 4)` with `2 * R_r > N + S + 1`. -/
def unrepPSC₁ : PSCParams :=
  ⟨⟨8, 4, 7, 3, 1, by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide⟩

/-- Counterexample parameter tuple `(N, R_r, S, K_c) = (8, 7, 3, 5)` with `2 * R_r > N + S + 1`. -/
def unrepPSC₂ : PSCParams :=
  ⟨⟨8, 5, 7, 3, 1, by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide⟩

/-- Witness showing why unrepaired `max K_c (N - Ω)` and `N - S - Ω` fail when
`2 * R_r > N + S + 1`, whereas the repaired `PSCParams` satisfy `R_r ≤ α₁` and `R_r - S ≤ α'₁`. -/
theorem unrepaired_params_fail_witness :
    (max unrepPSC₁.toRDCDSParams.K_c (unrepPSC₁.toRDCDSParams.N - unrepPSC₁.toRDCDSParams.omega) +
        1 < unrepPSC₁.toRDCDSParams.R_r ∧ unrepPSC₁.toRDCDSParams.R_r ≤ unrepPSC₁.α₁) ∧
      (unrepPSC₂.toRDCDSParams.N - unrepPSC₂.toRDCDSParams.S - unrepPSC₂.toRDCDSParams.omega <
        unrepPSC₂.toRDCDSParams.R_r - unrepPSC₂.toRDCDSParams.S ∧
        unrepPSC₂.toRDCDSParams.R_r - unrepPSC₂.toRDCDSParams.S ≤ unrepPSC₂.α'₁) := by
  decide

end ParametersAndPSCGen

end Papers.arxiv_2511_08278
