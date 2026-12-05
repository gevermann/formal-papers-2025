module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğuz Alp Ağırbaş, Anıl Ata, Eren Demirci,
   Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Ahmet Berk Kavruk, Mustafa Mullahasanoğlu,
   Zehra Özcan, Cansu Özdemir, Irmak Özgüç, Sinan Ulaş Öztürk, Uveys Turhan, Ali Mert T. Yetkin,
   Yunus Emre Yıldırım, Reyhan Yumuşak, "Ising 100: review of solutions", arXiv:2504.09661 (v1),
   https://arxiv.org/abs/2504.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09661.KaufmanSpinor

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Kaufman's Spinor Analysis: Hadamard Basis Change, Spin Parity, and Sector Reduction

Formalization of Subsection 6.3 and the spin-sector trace reduction of Subsection 6.4
(`chapter:6.5`, lines 4197–4366) of "Ising 100: review of solutions" (`arXiv:2504.09661v1`),
bridging the Pauli/Clifford operators of `KaufmanSpinor` to the block-circulant diagonalization
and four-product partition formula of `KaufmanSpinorSpectrum`:

1. **Hadamard basis change**: the involution `kaufmanBasisChange` interchanging $X_r$ and $Z_r$
   and negating $Y_r$, with its action on the Jordan–Wigner generators $\Gamma_k$ and bilinears.
2. **Spin parity and sector projectors**: `kaufmanParity` ($U_X = \prod_r X_r$), `kaufmanParityZ`
   ($U_Z = \prod_r Z_r$), anticommutation with $\Gamma_k$, boundary bilinear identity
   $i \Gamma_0 \Gamma_{2n-1} = U_X Z_{n-1} Z_0$, projectors `kaufmanProj`, sector-restricted
   operators `kaufmanVaSector` and `kaufmanV0Spin`, and the exact parity-sector trace reduction
   `trace_kaufmanTransfer_pow_eq_sector_sum`.
3. **Diagonal spin representatives and even-sign sum**: `kaufmanDiagSpin`, its $g$-conjugation to
   a diagonal operator, the exact even-sign identity `evenSignSum_eq_cosh_add_sinh`, and the
   sector-projected trace formula `trace_parityLinear_mul_kaufmanDiagSpin_pow`.

## Source correspondence
- Section 6 (`chapter:6.5`), lines 4197–4366 of `arXiv:2504.09661v1`.
-/

public section

namespace Papers.arxiv_2504_09661

open Complex QuantumInformation ProbabilityTheory

/-! ### 1. Hadamard Basis Change $g$ (L4197–4244) -/

private lemma end_mul_apply {n : ℕ} (A B : QubitSpace n →ₗ[ℂ] QubitSpace n) (ψ : QubitSpace n) :
    (A * B) ψ = A (B ψ) := rfl

private lemma end_one_apply {n : ℕ} (ψ : QubitSpace n) :
    (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) ψ = ψ := rfl

private lemma bitSpin_not (b : Bool) : bitSpin (!b) = -bitSpin b := by
  cases b <;> simp

private lemma bitSpin_sq (b : Bool) : bitSpin b * bitSpin b = 1 := by
  cases b <;> simp

private lemma conj_mul {R : Type*} [Ring R] {g : R} (hg : g * g = 1) (A B : R) :
    g * (A * B) * g = (g * A * g) * (g * B * g) := by
  calc g * (A * B) * g = g * A * 1 * B * g := by simp [mul_assoc]
    _ = g * A * (g * g) * B * g := by rw [hg]
    _ = (g * A * g) * (g * B * g) := by simp [mul_assoc]

private lemma conj_list_prod {R : Type*} [Ring R] {g : R} (hg : g * g = 1) :
    ∀ l : List R, g * l.prod * g = (l.map fun A ↦ g * A * g).prod
  | [] => by simp [hg]
  | A :: tl => by
    rw [List.prod_cons, List.map_cons, List.prod_cons, conj_mul hg, conj_list_prod hg tl]

private def hadamardSite {n : ℕ} (r : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  pauliXOp r + pauliZOp r

private lemma hadamardSite_mul_self {n : ℕ} (r : Fin n) :
    hadamardSite r * hadamardSite r = (2 : ℂ) • 1 := by
  ext ψ x
  simp only [hadamardSite, LinearMap.add_apply, end_mul_apply, pauliXOp_apply, pauliZOp_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, LinearMap.smul_apply, end_one_apply,
    bitFlip_bitFlip, bitFlip_same, bitSpin_not, Complex.ofReal_neg]
  cases x r <;> simp <;> ring

private lemma hadamardSite_comm_of_ne {n : ℕ} {r s : Fin n} (hrs : r ≠ s) :
    Commute (hadamardSite r) (hadamardSite s) := by
  unfold hadamardSite
  exact ((kaufman_pauliXOp_comm r s).add_right (kaufman_pauliXOp_comm_pauliZOp_of_ne hrs)).add_left
    (((kaufman_pauliXOp_comm_pauliZOp_of_ne hrs.symm).symm).add_right (kaufman_pauliZOp_comm r s))

private lemma hadamardSite_conj_pauliXOp {n : ℕ} (r : Fin n) :
    hadamardSite r * pauliXOp r * hadamardSite r = (2 : ℂ) • pauliZOp r := by
  ext ψ x
  simp only [hadamardSite, LinearMap.add_apply, end_mul_apply, pauliXOp_apply, pauliZOp_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, LinearMap.smul_apply, bitFlip_bitFlip,
    bitFlip_same, bitSpin_not, Complex.ofReal_neg]
  cases x r <;> simp <;> ring

private lemma hadamardSite_conj_pauliYOp {n : ℕ} (r : Fin n) :
    hadamardSite r * pauliYOp r * hadamardSite r = (2 : ℂ) • (-pauliYOp r) := by
  ext ψ x
  simp only [hadamardSite, LinearMap.add_apply, LinearMap.neg_apply, end_mul_apply,
    pauliXOp_apply, pauliYOp_apply, pauliZOp_apply, PiLp.add_apply, PiLp.neg_apply,
    PiLp.smul_apply, smul_eq_mul, LinearMap.smul_apply, bitFlip_bitFlip, bitFlip_same,
    bitSpin_not, Complex.ofReal_neg]
  cases x r <;> simp <;> ring

private lemma hadamardSite_comm_pauliYOp_of_ne {n : ℕ} {j r : Fin n} (hjr : j ≠ r) :
    Commute (hadamardSite j) (pauliYOp r) := by
  ext ψ x
  have hflip : bitFlip j (bitFlip r x) = bitFlip r (bitFlip j x) := by
    ext k; by_cases hkj : k = j <;> by_cases hkr : k = r <;> simp_all [bitFlip_eval]
  simp only [hadamardSite, end_mul_apply, LinearMap.add_apply, pauliXOp_apply, pauliYOp_apply,
    pauliZOp_apply, PiLp.add_apply, bitFlip_ne _ hjr.symm, bitFlip_ne _ hjr, hflip]
  ring

/-- Kaufman's basis-change operator $g = 2^{-n/2} \prod_{r=0}^{n-1} (X_r + Z_r)$ on `QubitSpace n`,
which interchanges $X_r$ and $Z_r$ and negates $Y_r$. -/
noncomputable def kaufmanBasisChange (n : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) •
    (List.ofFn fun r : Fin n ↦ pauliXOp r + pauliZOp r).prod

/-- Definitional expansion of `kaufmanBasisChange`. -/
theorem kaufmanBasisChange_def (n : ℕ) :
    kaufmanBasisChange n =
      (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) •
        (List.ofFn fun r : Fin n ↦ pauliXOp r + pauliZOp r).prod := by
  rfl

private lemma hadamardList_mul_self {n : ℕ} :
    ∀ (l : List (Fin n)), l.Nodup →
      (l.map hadamardSite).prod * (l.map hadamardSite).prod = ((2 : ℂ) ^ l.length) • 1
  | [], _ => by simp
  | i :: tl, hl => by
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, List.length_cons]
    have hcomm : Commute ((tl.map hadamardSite).prod) (hadamardSite i) := by
      refine Commute.list_prod_left _ _ fun A hA ↦ ?_
      rcases List.mem_map.mp hA with ⟨j, hj, rfl⟩
      exact hadamardSite_comm_of_ne (fun h ↦ hl.1 (h ▸ hj))
    calc
      (hadamardSite i * (tl.map hadamardSite).prod) *
          (hadamardSite i * (tl.map hadamardSite).prod) =
          hadamardSite i * ((tl.map hadamardSite).prod * hadamardSite i) *
            (tl.map hadamardSite).prod := by simp [mul_assoc]
      _ = (hadamardSite i * hadamardSite i) *
            ((tl.map hadamardSite).prod * (tl.map hadamardSite).prod) := by
          rw [hcomm.eq]; simp [mul_assoc]
      _ = ((2 : ℂ) ^ (tl.length + 1)) • 1 := by
          rw [hadamardSite_mul_self, hadamardList_mul_self tl hl.2, smul_mul_smul_comm, one_mul,
            pow_succ, mul_comm]

private lemma scalar_two_rpow_neg_half_sq_mul_pow (n : ℕ) :
    (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
      ((((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (2 : ℂ) ^ n) = 1 := by
  have hreal : (2 : ℝ) ^ (-(n : ℝ) / 2) * ((2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ n) = 1 := by
    rw [← mul_assoc, ← Real.rpow_add two_pos, show -(n : ℝ) / 2 + -(n : ℝ) / 2 = -(n : ℝ) by ring,
      ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
  exact_mod_cast hreal

/-- Involution property $g^2 = 1$ of `kaufmanBasisChange`. -/
@[simp]
theorem kaufmanBasisChange_mul_self (n : ℕ) :
    kaufmanBasisChange n * kaufmanBasisChange n = 1 := by
  rw [kaufmanBasisChange_def]
  change ((((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) • (List.ofFn hadamardSite).prod) *
    ((((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) • (List.ofFn hadamardSite).prod) = 1
  rw [smul_mul_smul_comm, List.ofFn_eq_map,
    hadamardList_mul_self (List.finRange n) (List.nodup_finRange n), List.length_finRange,
    smul_smul, mul_assoc, scalar_two_rpow_neg_half_sq_mul_pow, one_smul]

private lemma hadamardList_conj_of_comm {n : ℕ} {P Q : QubitSpace n →ₗ[ℂ] QubitSpace n}
    (r : Fin n) (hconj : hadamardSite r * P * hadamardSite r = Q)
    (hcomm : ∀ j : Fin n, j ≠ r → Commute (hadamardSite j) P) :
    ∀ (l : List (Fin n)), l.Nodup →
      (l.map hadamardSite).prod * P * (l.map hadamardSite).prod =
        if r ∈ l then ((2 : ℂ) ^ (l.length - 1)) • Q else ((2 : ℂ) ^ l.length) • P
  | [], _ => by simp
  | i :: tl, hl => by
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, List.length_cons]
    have hcomm_i : Commute ((tl.map hadamardSite).prod) (hadamardSite i) := by
      refine Commute.list_prod_left _ _ fun A hA ↦ ?_
      rcases List.mem_map.mp hA with ⟨j, hj, rfl⟩
      exact hadamardSite_comm_of_ne (fun h ↦ hl.1 (h ▸ hj))
    by_cases hir : i = r
    · subst hir
      have hcomm_tl : Commute ((tl.map hadamardSite).prod) P := by
        refine Commute.list_prod_left _ _ fun A hA ↦ ?_
        rcases List.mem_map.mp hA with ⟨j, hj, rfl⟩
        exact hcomm j (fun h ↦ hl.1 (h ▸ hj))
      have hrmem : i ∈ i :: tl := List.mem_cons_self
      simp only [hrmem, ↓reduceIte, Nat.add_sub_cancel]
      calc
        (hadamardSite i * (tl.map hadamardSite).prod) * P *
            (hadamardSite i * (tl.map hadamardSite).prod) =
            hadamardSite i * ((tl.map hadamardSite).prod * P) *
              hadamardSite i * (tl.map hadamardSite).prod := by simp [mul_assoc]
        _ = hadamardSite i * P * ((tl.map hadamardSite).prod * hadamardSite i) *
              (tl.map hadamardSite).prod := by rw [hcomm_tl.eq]; simp [mul_assoc]
        _ = (hadamardSite i * P * hadamardSite i) *
              ((tl.map hadamardSite).prod * (tl.map hadamardSite).prod) := by
            rw [hcomm_i.eq]; simp [mul_assoc]
        _ = ((2 : ℂ) ^ tl.length) • Q := by
            rw [hconj, hadamardList_mul_self tl hl.2, mul_smul_comm, mul_one]
    · have hmem_iff : (r ∈ i :: tl) ↔ r ∈ tl := by simp [Ne.symm hir]
      simp only [hmem_iff]
      have hstep :
          (hadamardSite i * (tl.map hadamardSite).prod) * P *
            (hadamardSite i * (tl.map hadamardSite).prod) =
          (hadamardSite i * hadamardSite i) *
            ((tl.map hadamardSite).prod * P * (tl.map hadamardSite).prod) := by
        have hci := hcomm i hir
        have hc_mid : Commute (hadamardSite i)
            ((tl.map hadamardSite).prod * P * (tl.map hadamardSite).prod) :=
          ((hcomm_i.symm).mul_right hci).mul_right hcomm_i.symm
        calc
          (hadamardSite i * (tl.map hadamardSite).prod) * P *
              (hadamardSite i * (tl.map hadamardSite).prod) =
              (hadamardSite i * (tl.map hadamardSite).prod) * P *
                ((tl.map hadamardSite).prod * hadamardSite i) := by rw [hcomm_i.symm.eq]
          _ = hadamardSite i *
                (((tl.map hadamardSite).prod * P * (tl.map hadamardSite).prod) *
                  hadamardSite i) := by simp [mul_assoc]
          _ = (hadamardSite i * hadamardSite i) *
                ((tl.map hadamardSite).prod * P * (tl.map hadamardSite).prod) := by
              rw [← hc_mid.eq, ← mul_assoc]
      rw [hstep, hadamardSite_mul_self, hadamardList_conj_of_comm r hconj hcomm tl hl.2]
      split_ifs with hrt
      · have hpos : 1 ≤ tl.length := List.length_pos_of_mem hrt
        rw [smul_mul_smul_comm, one_mul, ← pow_succ',
          show tl.length - 1 + 1 = tl.length by omega, Nat.add_sub_cancel]
      · rw [smul_mul_smul_comm, one_mul, ← pow_succ']

private lemma kaufmanBasisChange_conj_site {n : ℕ} {P Q : QubitSpace n →ₗ[ℂ] QubitSpace n}
    (r : Fin n) (hconj : hadamardSite r * P * hadamardSite r = (2 : ℂ) • Q)
    (hcomm : ∀ j : Fin n, j ≠ r → Commute (hadamardSite j) P) :
    kaufmanBasisChange n * P * kaufmanBasisChange n = Q := by
  rw [kaufmanBasisChange_def]
  change ((((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) • (List.ofFn hadamardSite).prod) * P *
    ((((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) • (List.ofFn hadamardSite).prod) = Q
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, List.ofFn_eq_map,
    hadamardList_conj_of_comm r hconj hcomm (List.finRange n) (List.nodup_finRange n)]
  have hmem : r ∈ List.finRange n := List.mem_finRange r
  have hlen : (List.finRange n).length = n := List.length_finRange
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero fun h ↦ Fin.elim0 (h ▸ r))
  simp only [hmem, ↓reduceIte, hlen, smul_smul]
  rw [← pow_succ, hn1, mul_assoc, scalar_two_rpow_neg_half_sq_mul_pow, one_smul]

/-- Basis-change conjugation $g X_r g = Z_r$. -/
@[simp]
theorem kaufmanBasisChange_conj_pauliXOp {n : ℕ} (r : Fin n) :
    kaufmanBasisChange n * pauliXOp r * kaufmanBasisChange n = pauliZOp r :=
  kaufmanBasisChange_conj_site r (hadamardSite_conj_pauliXOp r) fun j hj ↦
    (kaufman_pauliXOp_comm j r).add_left ((kaufman_pauliXOp_comm_pauliZOp_of_ne hj.symm).symm)

/-- Basis-change conjugation $g Z_r g = X_r$. -/
@[simp]
theorem kaufmanBasisChange_conj_pauliZOp {n : ℕ} (r : Fin n) :
    kaufmanBasisChange n * pauliZOp r * kaufmanBasisChange n = pauliXOp r := by
  have h := congrArg (fun A ↦ kaufmanBasisChange n * A * kaufmanBasisChange n)
    (kaufmanBasisChange_conj_pauliXOp r)
  calc kaufmanBasisChange n * pauliZOp r * kaufmanBasisChange n =
      (kaufmanBasisChange n * kaufmanBasisChange n) * pauliXOp r *
        (kaufmanBasisChange n * kaufmanBasisChange n) := by rw [← h]; simp only [mul_assoc]
    _ = pauliXOp r := by rw [kaufmanBasisChange_mul_self, one_mul, mul_one]

/-- Basis-change conjugation $g Y_r g = -Y_r$. -/
@[simp]
theorem kaufmanBasisChange_conj_pauliYOp {n : ℕ} (r : Fin n) :
    kaufmanBasisChange n * pauliYOp r * kaufmanBasisChange n = -pauliYOp r :=
  kaufmanBasisChange_conj_site r (hadamardSite_conj_pauliYOp r) fun _ hj ↦
    hadamardSite_comm_pauliYOp_of_ne hj

/-- Dual Jordan–Wigner $Z$-string $\prod_{j < r} Z_j$ on `QubitSpace n`. -/
def kaufmanJWPrefixZ (n : ℕ) (r : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  ((List.finRange n).filter (fun j ↦ j.val < r) |>.map fun j ↦ pauliZOp j).prod

private lemma kaufmanBasisChange_conj_jwPrefix (n r : ℕ) :
    kaufmanBasisChange n * kaufmanJWPrefix n r * kaufmanBasisChange n = kaufmanJWPrefixZ n r := by
  have hdef : kaufmanJWPrefix n r =
      (((List.finRange n).filter fun j ↦ decide (j.val < r)).map pauliXOp).prod := rfl
  rw [hdef]
  unfold kaufmanJWPrefixZ
  rw [conj_list_prod (kaufmanBasisChange_mul_self n), List.map_map]
  exact congrArg List.prod (List.map_congr_left fun j _ ↦ kaufmanBasisChange_conj_pauliXOp j)

/-- Conjugation of $\Gamma_{2r}$ by `kaufmanBasisChange`:
$g \Gamma_{2r} g = (\prod_{j < r} Z_j) X_r$. -/
theorem kaufmanBasisChange_conj_gamma_even {n : ℕ} (r : Fin n) :
    kaufmanBasisChange n * kaufmanGamma n ⟨2 * r.val, by omega⟩ * kaufmanBasisChange n =
      kaufmanJWPrefixZ n r.val * pauliXOp r := by
  have hge : kaufmanGamma n ⟨2 * r.val, by omega⟩ = kaufmanJWPrefix n r.val * pauliZOp r := by
    rw [kaufmanGamma_def]
    have he : (2 * r.val) % 2 = 0 := by omega
    have hd : (2 * r.val) / 2 = r.val := by omega
    simp [he, hd]
  rw [hge, conj_mul (kaufmanBasisChange_mul_self n), kaufmanBasisChange_conj_jwPrefix,
    kaufmanBasisChange_conj_pauliZOp]

/-- Conjugation of $\Gamma_{2r+1}$ by `kaufmanBasisChange`, preserving the minus sign from
$g Y_r g = -Y_r$: $g \Gamma_{2r+1} g = -(\prod_{j < r} Z_j) Y_r$. -/
theorem kaufmanBasisChange_conj_gamma_odd {n : ℕ} (r : Fin n) :
    kaufmanBasisChange n * kaufmanGamma n ⟨2 * r.val + 1, by omega⟩ * kaufmanBasisChange n =
      -(kaufmanJWPrefixZ n r.val * pauliYOp r) := by
  have hgo : kaufmanGamma n ⟨2 * r.val + 1, by omega⟩ = kaufmanJWPrefix n r.val * pauliYOp r := by
    rw [kaufmanGamma_def]
    have hd : (2 * r.val + 1) / 2 = r.val := by omega
    simp [hd]
  rw [hgo, conj_mul (kaufmanBasisChange_mul_self n), kaufmanBasisChange_conj_jwPrefix,
    kaufmanBasisChange_conj_pauliYOp, mul_neg]

/-- Diagonal bilinear identity in the $g$-transformed basis:
$i (g \Gamma_{2r} g)(g \Gamma_{2r+1} g) = Z_r$. -/
theorem kaufmanBasisChange_conj_even_mul_odd {n : ℕ} (r : Fin n) :
    I • ((kaufmanBasisChange n * kaufmanGamma n ⟨2 * r.val, by omega⟩ * kaufmanBasisChange n) *
      (kaufmanBasisChange n * kaufmanGamma n ⟨2 * r.val + 1, by omega⟩ * kaufmanBasisChange n)) =
      pauliZOp r := by
  rw [← conj_mul (kaufmanBasisChange_mul_self n), ← smul_mul_assoc, ← mul_smul_comm,
    kaufmanGamma_even_mul_odd, kaufmanBasisChange_conj_pauliXOp]

/-! ### 2. Spin Parity, Projectors & Sector Reduction (L4245–4366) -/

/-- Spin-flip parity operator $U = X_0 X_1 \cdots X_{n-1}$ on `QubitSpace n`. -/
def kaufmanParity (n : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (List.ofFn fun r : Fin n ↦ pauliXOp r).prod

/-- $Z$-basis parity operator $U' = Z_0 Z_1 \cdots Z_{n-1}$ on `QubitSpace n`. -/
def kaufmanParityZ (n : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (List.ofFn fun r : Fin n ↦ pauliZOp r).prod

private lemma list_pauliXOp_apply {n : ℕ} :
    ∀ (l : List (Fin n)), l.Nodup → ∀ (ψ : QubitSpace n) (x : Fin n → Bool),
      (((l.map fun j ↦ pauliXOp j).prod) ψ).ofLp x =
        ψ.ofLp (fun i ↦ if i ∈ l then !x i else x i)
  | [], _, ψ, x => by simp
  | j :: tl, hl, ψ, x => by
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, end_mul_apply, pauliXOp_apply,
      list_pauliXOp_apply tl hl.2]
    refine congrArg (fun z ↦ ψ.ofLp z) (funext fun i ↦ ?_)
    by_cases hij : i = j
    · subst hij; simp [hl.1]
    · simp [hij, bitFlip_ne _ hij]

/-- Coordinate evaluation of `kaufmanParity`: flips all $n$ spin bits simultaneously. -/
@[simp]
theorem kaufmanParity_apply (n : ℕ) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (kaufmanParity n ψ).ofLp x = ψ.ofLp (fun i ↦ !x i) := by
  unfold kaufmanParity
  rw [List.ofFn_eq_map, list_pauliXOp_apply (List.finRange n) (List.nodup_finRange n)]
  simp [List.mem_finRange]

private lemma list_pauliZOp_apply {n : ℕ} :
    ∀ (l : List (Fin n)) (ψ : QubitSpace n) (x : Fin n → Bool),
      (((l.map fun j ↦ pauliZOp j).prod) ψ).ofLp x =
        ((l.map fun j ↦ bitSpin (x j)).prod : ℂ) * ψ.ofLp x
  | [], ψ, x => by simp
  | j :: tl, ψ, x => by
    rw [List.map_cons, List.prod_cons, end_mul_apply, pauliZOp_apply, list_pauliZOp_apply tl,
      List.map_cons, List.prod_cons, Complex.ofReal_mul, mul_assoc]

/-- Coordinate evaluation of `kaufmanParityZ`: multiplies `ket x` by $\prod_{i=0}^{n-1} s_i$. -/
@[simp]
theorem kaufmanParityZ_apply (n : ℕ) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (kaufmanParityZ n ψ).ofLp x = ((∏ i : Fin n, bitSpin (x i) : ℝ) : ℂ) * ψ.ofLp x := by
  unfold kaufmanParityZ
  rw [List.ofFn_eq_map, list_pauliZOp_apply, ← List.ofFn_eq_map, Fin.prod_ofFn]

/-- Involution property $U^2 = 1$ of `kaufmanParity`. -/
@[simp]
theorem kaufmanParity_mul_self (n : ℕ) : kaufmanParity n * kaufmanParity n = 1 := by
  ext ψ x; simp

/-- Involution property $(U')^2 = 1$ of `kaufmanParityZ`. -/
@[simp]
theorem kaufmanParityZ_mul_self (n : ℕ) : kaufmanParityZ n * kaufmanParityZ n = 1 := by
  ext ψ x
  simp only [end_mul_apply, kaufmanParityZ_apply, end_one_apply, ← mul_assoc, ← Complex.ofReal_mul,
    ← Finset.prod_mul_distrib, bitSpin_sq, Finset.prod_const_one, Complex.ofReal_one, one_mul]

/-- Self-adjointness $\langle U \psi, \varphi \rangle = \langle \psi, U \varphi \rangle$ of
`kaufmanParity` on `QubitSpace n`. -/
theorem inner_kaufmanParity_left (n : ℕ) (ψ φ : QubitSpace n) :
    @inner ℂ (QubitSpace n) _ (kaufmanParity n ψ) φ =
      @inner ℂ (QubitSpace n) _ ψ (kaufmanParity n φ) := by
  simp only [PiLp.inner_apply, kaufmanParity_apply]
  let eFlip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x i ↦ !x i
      invFun := fun x i ↦ !x i
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun x ↦ by ext i; simp }
  exact Fintype.sum_equiv eFlip _ _ fun x ↦ by simp [eFlip]

/-- Conjugation $g U g = U'$ relating `kaufmanParity` and `kaufmanParityZ`. -/
theorem kaufmanBasisChange_conj_parity (n : ℕ) :
    kaufmanBasisChange n * kaufmanParity n * kaufmanBasisChange n = kaufmanParityZ n := by
  unfold kaufmanParity kaufmanParityZ
  rw [List.ofFn_eq_map, List.ofFn_eq_map, conj_list_prod (kaufmanBasisChange_mul_self n),
    List.map_map]
  exact congrArg List.prod (List.map_congr_left fun r _ ↦ kaufmanBasisChange_conj_pauliXOp r)

/-- Anticommutation $U \Gamma_k = -\Gamma_k U$ of `kaufmanParity` with every Jordan–Wigner
generator. -/
theorem kaufmanParity_anticomm_gamma (n : ℕ) (k : Fin (2 * n)) :
    kaufmanParity n * kaufmanGamma n k = -(kaufmanGamma n k * kaufmanParity n) := by
  ext ψ x
  simp only [end_mul_apply, LinearMap.neg_apply, PiLp.neg_apply, kaufmanParity_apply,
    kaufmanGamma_apply, bitSpin_not, Complex.ofReal_neg]
  have hcfg : (fun i : Fin n ↦ if i.val < (k.val + 1) / 2 then !!x i else !x i) =
      (fun i : Fin n ↦ !(if i.val < (k.val + 1) / 2 then !x i else x i)) := by
    ext i; by_cases hi : i.val < (k.val + 1) / 2 <;> simp [hi]
  rw [hcfg]
  ring

private lemma commute_kaufmanParity_gamma_mul (n : ℕ) (k l : Fin (2 * n)) :
    Commute (kaufmanParity n) (kaufmanGamma n k * kaufmanGamma n l) := by
  rw [Commute, SemiconjBy, ← mul_assoc, kaufmanParity_anticomm_gamma, neg_mul, mul_assoc,
    kaufmanParity_anticomm_gamma, mul_neg, neg_neg, ← mul_assoc]

/-- Boundary Jordan–Wigner bilinear identity: for $n \ge 1$,
$i \Gamma_0 \Gamma_{2n-1} = U_X Z_{n-1} Z_0$. -/
theorem kaufmanGamma_zero_mul_last {n : ℕ} (hn : 1 ≤ n) :
    I • (kaufmanGamma n ⟨0, by omega⟩ * kaufmanGamma n ⟨2 * n - 1, by omega⟩) =
      kaufmanParity n * (pauliZOp ⟨n - 1, by omega⟩ * pauliZOp ⟨0, by omega⟩) := by
  ext ψ x
  have he0 : (0 : ℕ) % 2 = 0 := rfl
  have hd0 : (0 : ℕ) / 2 = 0 := rfl
  have ho1 : ¬ (2 * n - 1) % 2 = 0 := by omega
  have hd1 : (2 * n - 1) / 2 = n - 1 := by omega
  have hm1 : (2 * n - 1 + 1) / 2 = n := by omega
  simp only [LinearMap.smul_apply, end_mul_apply, kaufmanGamma_apply, kaufmanParity_apply,
    pauliZOp_apply, PiLp.smul_apply, smul_eq_mul, he0, ho1, ↓reduceIte, hd0, hd1, hm1,
    one_mul, bitSpin_not, Complex.ofReal_neg, Nat.not_lt_zero]
  have hcfgn : (fun i : Fin n ↦ if i.val < n then !x i else x i) = fun i ↦ !x i := by
    ext i; simp [i.isLt]
  rw [hcfgn]
  calc _ = -(I * I) * (bitSpin (x ⟨0, by omega⟩) : ℂ) *
        (bitSpin (x ⟨n - 1, by omega⟩) : ℂ) * ψ.ofLp (fun i ↦ !x i) := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

/-- Spin parity commutes with $V^a$. -/
theorem commute_kaufmanParity_va (n : ℕ) (a : ℝ) :
    Commute (kaufmanParity n) (kaufmanVa n a) := by
  ext ψ x
  simp [kaufmanParity_apply, kaufmanVa_apply, bitSpin_not]

/-- Spin parity commutes with $V^b$. -/
theorem commute_kaufmanParity_vb (n : ℕ) (b : ℝ) :
    Commute (kaufmanParity n) (kaufmanVb n b) := by
  ext ψ x
  simp only [end_mul_apply, kaufmanParity_apply, kaufmanVb_apply]
  let eFlip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun z i ↦ !z i
      invFun := fun z i ↦ !z i
      left_inv := fun z ↦ by ext i; simp
      right_inv := fun z ↦ by ext i; simp }
  exact Fintype.sum_equiv eFlip _ _ fun z ↦ by simp [eFlip, bitSpin_not]

/-- Spin parity commutes with the full transfer operator $T = V^a V^b$. -/
theorem commute_kaufmanParity_transfer (n : ℕ) (a b : ℝ) :
    Commute (kaufmanParity n) (kaufmanTransfer n a b) :=
  (commute_kaufmanParity_va n a).mul_right (commute_kaufmanParity_vb n b)

/-- Parity sector projector $P^\pm = \frac{1}{2}(1 \pm U_X)$ on `QubitSpace n`, with `pos = true`
for $P^+$ and `pos = false` for $P^-$. -/
noncomputable def kaufmanProj (n : ℕ) (pos : Bool) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (2⁻¹ : ℂ) • (1 + (if pos then (1 : ℂ) else -1) • kaufmanParity n)

/-- Definitional expansion of `kaufmanProj`. -/
theorem kaufmanProj_def (n : ℕ) (pos : Bool) :
    kaufmanProj n pos = (2⁻¹ : ℂ) • (1 + (if pos then (1 : ℂ) else -1) • kaufmanParity n) := by
  rfl

/-- Completeness $P^+ + P^- = 1$ of the parity projectors. -/
@[simp]
theorem kaufmanProj_add (n : ℕ) : kaufmanProj n true + kaufmanProj n false = 1 := by
  ext ψ x
  simp only [kaufmanProj, ↓reduceIte, Bool.false_eq_true, one_smul, neg_one_smul,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, end_one_apply,
    PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  ring

/-- Idempotence $(P^\pm)^2 = P^\pm$ of the parity projectors. -/
@[simp]
theorem kaufmanProj_mul_self (n : ℕ) (pos : Bool) :
    kaufmanProj n pos * kaufmanProj n pos = kaufmanProj n pos := by
  ext ψ x
  cases pos <;>
    simp only [kaufmanProj, ↓reduceIte, Bool.false_eq_true, one_smul, neg_one_smul,
      end_mul_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply,
      end_one_apply, kaufmanParity_apply, Bool.not_not, PiLp.add_apply, PiLp.smul_apply,
      PiLp.neg_apply, smul_eq_mul] <;>
    ring

/-- Mutual orthogonality $P^\pm P^\mp = 0$ of the parity projectors. -/
@[simp]
theorem kaufmanProj_mul_not (n : ℕ) (pos : Bool) :
    kaufmanProj n pos * kaufmanProj n (!pos) = 0 := by
  ext ψ x
  cases pos <;>
    simp only [Bool.not_true, Bool.not_false, kaufmanProj, ↓reduceIte, Bool.false_eq_true,
      one_smul, neg_one_smul, end_mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.neg_apply, LinearMap.zero_apply, end_one_apply, kaufmanParity_apply, Bool.not_not,
      PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul] <;>
    ring

/-- Parity eigenvalue absorption $P^\pm U_X = \pm P^\pm$. -/
theorem kaufmanProj_mul_parity (n : ℕ) (pos : Bool) :
    kaufmanProj n pos * kaufmanParity n = (if pos then (1 : ℂ) else -1) • kaufmanProj n pos := by
  ext ψ x
  cases pos <;>
    simp only [kaufmanProj, ↓reduceIte, Bool.false_eq_true, one_smul, neg_one_smul,
      end_mul_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply,
      end_one_apply, kaufmanParity_apply, Bool.not_not, PiLp.add_apply, PiLp.smul_apply,
      PiLp.neg_apply, smul_eq_mul] <;>
    ring

/-- Sector-restricted intra-row operator $V^{a, \pm}$ expressed as a product of plane rotation spin
lifts:
$V^{a, \pm} = \bigl(\prod_{r=0}^{n-2} \exp(i a \Gamma_{2r+1} \Gamma_{2r+2})\bigr)
\exp(\pm i a \Gamma_0 \Gamma_{2n-1})$. -/
noncomputable def kaufmanVaSector (n : ℕ) (pos : Bool) (a : ℝ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  if hn : 1 ≤ n then
    (List.ofFn fun r : Fin (n - 1) ↦
      kaufmanPlaneRot n ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val + 2, by omega⟩
        (2 * (a : ℂ) * I)).prod *
      kaufmanPlaneRot n ⟨0, by omega⟩ ⟨2 * n - 1, by omega⟩
        ((if pos then (2 : ℂ) else -2) * (a : ℂ) * I)
  else 1

/-- Explicit factorization of `kaufmanVaSector` for $n \ge 1$. -/
theorem kaufmanVaSector_of_one_le {n : ℕ} (hn : 1 ≤ n) (pos : Bool) (a : ℝ) :
    kaufmanVaSector n pos a =
      (List.ofFn fun r : Fin (n - 1) ↦
        kaufmanPlaneRot n ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val + 2, by omega⟩
          (2 * (a : ℂ) * I)).prod *
        kaufmanPlaneRot n ⟨0, by omega⟩ ⟨2 * n - 1, by omega⟩
          ((if pos then (2 : ℂ) else -2) * (a : ℂ) * I) := by
  unfold kaufmanVaSector
  simp only [hn, ↓reduceDIte]

/-- Pure-imaginary plane rotation identity:
`kaufmanPlaneRot n k l (2 * θ * I) = kaufmanExpPauli θ (I • (Γ_k * Γ_l))`. -/
theorem kaufmanPlaneRot_imag_eq {n : ℕ} (k l : Fin (2 * n)) (θ : ℝ) :
    kaufmanPlaneRot n k l (2 * (θ : ℂ) * I) =
      kaufmanExpPauli (θ : ℂ) (I • (kaufmanGamma n k * kaufmanGamma n l)) := by
  rw [kaufmanPlaneRot_def, kaufmanExpPauli_def,
    show (2 * (θ : ℂ) * I) / 2 = (θ : ℂ) * I by ring,
    Complex.cos_mul_I, Complex.sin_mul_I, smul_smul, mul_comm _ I]

/-- Sector projection identity $P^\pm V^a = P^\pm V^{a, \pm}$ for $n \ge 1$. -/
theorem kaufmanProj_mul_kaufmanVa {n : ℕ} (hn : 1 ≤ n) (pos : Bool) (a : ℝ) :
    kaufmanProj n pos * kaufmanVa n a = kaufmanProj n pos * kaufmanVaSector n pos a := by
  rw [kaufmanVa_eq_prod_exp, kaufmanVaSector_of_one_le hn]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsplit :
      (List.ofFn fun ν : Fin (m + 1) ↦
        kaufmanExpPauli (a : ℂ) (pauliZOp ν * pauliZOp (finNext ν))).prod =
      (List.ofFn fun r : Fin m ↦
        kaufmanExpPauli (a : ℂ)
          (pauliZOp r.castSucc * pauliZOp (finNext r.castSucc))).prod *
        kaufmanExpPauli (a : ℂ) (pauliZOp (Fin.last m) * pauliZOp (finNext (Fin.last m))) := by
    rw [List.ofFn_succ', List.prod_concat]
  rw [hsplit]
  have hint :
      (List.ofFn fun r : Fin m ↦
        kaufmanExpPauli (a : ℂ)
          (pauliZOp r.castSucc * pauliZOp (finNext r.castSucc))).prod =
      (List.ofFn fun r : Fin (m + 1 - 1) ↦
        kaufmanPlaneRot (m + 1) ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val + 2, by omega⟩
          (2 * (a : ℂ) * I)).prod := by
    refine congrArg List.prod (List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_)
    simp only [List.getElem_ofFn]
    have hlt : i < m := by simpa using hi1
    have hfn : finNext (⟨i, hlt⟩ : Fin m).castSucc = ⟨i + 1, by omega⟩ :=
      Fin.ext (by simp [finNext_val, Nat.mod_eq_of_lt (by omega : i + 1 < m + 1)])
    have hbil : I • (kaufmanGamma (m + 1) ⟨2 * i + 1, by omega⟩ *
        kaufmanGamma (m + 1) ⟨2 * i + 2, by omega⟩) =
        pauliZOp (⟨i, hlt⟩ : Fin m).castSucc * pauliZOp ⟨i + 1, by omega⟩ := by
      have hne : (⟨2 * (i + 1), by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨2 * i + 1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
      have hanti := kaufmanGamma_mul_of_ne (n := m + 1) hne
      have hsucc := kaufmanGamma_succ_even_mul_odd (n := m + 1) ⟨i, by omega⟩ (by dsimp only; omega)
      have hidx : (⟨2 * (i + 1), by omega⟩ : Fin (2 * (m + 1))) = ⟨2 * i + 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [← hidx]
      calc I • (kaufmanGamma (m + 1) ⟨2 * i + 1, by omega⟩ *
              kaufmanGamma (m + 1) ⟨2 * (i + 1), by omega⟩) =
            (-I) • (kaufmanGamma (m + 1) ⟨2 * (i + 1), by omega⟩ *
              kaufmanGamma (m + 1) ⟨2 * i + 1, by omega⟩) := by
            rw [hanti, smul_neg, neg_smul, neg_neg]
        _ = pauliZOp ⟨i, by omega⟩ * pauliZOp ⟨i + 1, by omega⟩ := hsucc
    rw [hfn, kaufmanPlaneRot_imag_eq, hbil]
  rw [hint]
  set intProd := (List.ofFn fun r : Fin (m + 1 - 1) ↦
    kaufmanPlaneRot (m + 1) ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val + 2, by omega⟩
      (2 * (a : ℂ) * I)).prod
  set bdryExp := kaufmanExpPauli (a : ℂ) (pauliZOp (Fin.last m) * pauliZOp (finNext (Fin.last m)))
  set bdryRot := kaufmanPlaneRot (m + 1) ⟨0, by omega⟩ ⟨2 * (m + 1) - 1, by omega⟩
    ((if pos then (2 : ℂ) else -2) * (a : ℂ) * I)
  have hcomm_int : Commute (kaufmanProj (m + 1) pos) intProd := by
    unfold kaufmanProj
    refine (Commute.one_left _).add_left (Commute.smul_left ?_ _) |>.smul_left _
    refine Commute.list_prod_right _ _ fun A hA ↦ ?_
    rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩
    rw [kaufmanPlaneRot_def]
    exact (Commute.one_right _).smul_right _ |>.add_right
      ((commute_kaufmanParity_gamma_mul (m + 1) _ _).smul_right _)
  have hbdry : kaufmanProj (m + 1) pos * bdryExp = kaufmanProj (m + 1) pos * bdryRot := by
    dsimp only [bdryExp, bdryRot]
    have hfn_last : finNext (Fin.last m) = (0 : Fin (m + 1)) :=
      Fin.ext (by simp [finNext_val])
    rw [hfn_last]
    have hbdry_zz : kaufmanProj (m + 1) pos *
        (pauliZOp (Fin.last m) * pauliZOp (0 : Fin (m + 1))) =
        (if pos then (1 : ℂ) else -1) •
          (kaufmanProj (m + 1) pos *
            (I • (kaufmanGamma (m + 1) ⟨0, by omega⟩ *
              kaufmanGamma (m + 1) ⟨2 * (m + 1) - 1, by omega⟩))) := by
      have hz := kaufmanGamma_zero_mul_last (n := m + 1) (by omega)
      have hlast : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
      have hz0 : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := rfl
      rw [hlast, hz0] at hz
      rw [hz, ← mul_assoc (kaufmanProj (m + 1) pos) (kaufmanParity (m + 1)),
        kaufmanProj_mul_parity, smul_mul_assoc, smul_smul]
      cases pos <;> simp
    have hexp_sign :
        kaufmanPlaneRot (m + 1) ⟨0, by omega⟩ ⟨2 * (m + 1) - 1, by omega⟩
            ((if pos then (2 : ℂ) else -2) * (a : ℂ) * I) =
          Complex.cosh (a : ℂ) • 1 +
            ((if pos then (1 : ℂ) else -1) * Complex.sinh (a : ℂ)) •
              (I • (kaufmanGamma (m + 1) ⟨0, by omega⟩ *
                kaufmanGamma (m + 1) ⟨2 * (m + 1) - 1, by omega⟩)) := by
      cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]
        have harg : (-2 : ℂ) * (a : ℂ) * I = 2 * ((-a : ℝ) : ℂ) * I := by push_cast; ring
        rw [harg, kaufmanPlaneRot_imag_eq, kaufmanExpPauli_def, Complex.ofReal_neg,
          Complex.cosh_neg, Complex.sinh_neg, neg_smul]
      · simp only [↓reduceIte, one_mul]
        rw [kaufmanPlaneRot_imag_eq, kaufmanExpPauli_def]
    rw [kaufmanExpPauli_def, hexp_sign, mul_add, mul_add, mul_smul_comm, mul_one, mul_smul_comm,
      mul_smul_comm, hbdry_zz, mul_smul_comm, smul_smul, mul_comm (Complex.sinh (a : ℂ))]
  calc kaufmanProj (m + 1) pos * (intProd * bdryExp) =
        (kaufmanProj (m + 1) pos * intProd) * bdryExp := by rw [mul_assoc]
    _ = intProd * (kaufmanProj (m + 1) pos * bdryExp) := by rw [hcomm_int.eq, mul_assoc]
    _ = intProd * (kaufmanProj (m + 1) pos * bdryRot) := by rw [hbdry]
    _ = (intProd * kaufmanProj (m + 1) pos) * bdryRot := by rw [mul_assoc]
    _ = kaufmanProj (m + 1) pos * (intProd * bdryRot) := by rw [← hcomm_int.eq, mul_assoc]

/-- Canonical block-diagonal spin representative
$S(K) = \prod_{r=0}^{n-1} \exp\bigl(\frac{i}{2} \gamma_r \Gamma_{2r} \Gamma_{2r+1}\bigr)$ on
`QubitSpace n`. -/
noncomputable def kaufmanDiagSpin (n : ℕ) (γ : Fin n → ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (List.ofFn fun r : Fin n ↦
    kaufmanPlaneRot n ⟨2 * r.val, by omega⟩ ⟨2 * r.val + 1, by omega⟩ ((γ r : ℂ) * I)).prod

/-- Definitional expansion of `kaufmanDiagSpin`. -/
theorem kaufmanDiagSpin_def (n : ℕ) (γ : Fin n → ℝ) :
    kaufmanDiagSpin n γ =
      (List.ofFn fun r : Fin n ↦
        kaufmanPlaneRot n ⟨2 * r.val, by omega⟩ ⟨2 * r.val + 1, by omega⟩
          ((γ r : ℂ) * I)).prod := by
  rfl

/-- Pauli-exponential form of `kaufmanDiagSpin`:
$\prod_{r=0}^{n-1} \exp(\frac{1}{2} \gamma_r X_r)$. -/
theorem kaufmanDiagSpin_eq_prod_expPauli (n : ℕ) (γ : Fin n → ℝ) :
    kaufmanDiagSpin n γ =
      (List.ofFn fun r : Fin n ↦ kaufmanExpPauli ((γ r / 2 : ℝ) : ℂ) (pauliXOp r)).prod := by
  unfold kaufmanDiagSpin
  refine congrArg List.prod (congrArg List.ofFn (funext fun r ↦ ?_))
  rw [show (γ r : ℂ) * I = 2 * ((γ r / 2 : ℝ) : ℂ) * I by push_cast; ring,
    kaufmanPlaneRot_imag_eq, kaufmanGamma_even_mul_odd]

private lemma commute_kaufmanExpPauli_pauliXOp {n : ℕ} (θ₁ θ₂ : ℂ) (i j : Fin n) :
    Commute (kaufmanExpPauli θ₁ (pauliXOp i)) (kaufmanExpPauli θ₂ (pauliXOp j)) := by
  ext ψ x
  have hflip : bitFlip i (bitFlip j x) = bitFlip j (bitFlip i x) := by
    ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all [bitFlip_eval]
  simp only [end_mul_apply, kaufmanExpPauli_def, LinearMap.add_apply, LinearMap.smul_apply,
    end_one_apply, pauliXOp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hflip]
  ring

/-- Additive homomorphism law
`kaufmanDiagSpin n γ₁ * kaufmanDiagSpin n γ₂ = kaufmanDiagSpin n (γ₁ + γ₂)`. -/
theorem kaufmanDiagSpin_mul_add (n : ℕ) (γ₁ γ₂ : Fin n → ℝ) :
    kaufmanDiagSpin n γ₁ * kaufmanDiagSpin n γ₂ = kaufmanDiagSpin n (fun r ↦ γ₁ r + γ₂ r) := by
  simp only [kaufmanDiagSpin_eq_prod_expPauli]
  have hlist : ∀ (l : List (Fin n)),
      (l.map fun r ↦ kaufmanExpPauli ((γ₁ r / 2 : ℝ) : ℂ) (pauliXOp r)).prod *
        (l.map fun r ↦ kaufmanExpPauli ((γ₂ r / 2 : ℝ) : ℂ) (pauliXOp r)).prod =
      (l.map fun r ↦ kaufmanExpPauli (((γ₁ r + γ₂ r) / 2 : ℝ) : ℂ) (pauliXOp r)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons r tl ih =>
      simp only [List.map_cons, List.prod_cons]
      have hcomm : Commute
          ((tl.map fun j ↦ kaufmanExpPauli ((γ₁ j / 2 : ℝ) : ℂ) (pauliXOp j)).prod)
          (kaufmanExpPauli ((γ₂ r / 2 : ℝ) : ℂ) (pauliXOp r)) := by
        refine Commute.list_prod_left _ _ fun A hA ↦ ?_
        rcases List.mem_map.mp hA with ⟨j, _, rfl⟩
        exact commute_kaufmanExpPauli_pauliXOp _ _ j r
      calc
        (kaufmanExpPauli ((γ₁ r / 2 : ℝ) : ℂ) (pauliXOp r) *
            (tl.map fun j ↦ kaufmanExpPauli ((γ₁ j / 2 : ℝ) : ℂ) (pauliXOp j)).prod) *
          (kaufmanExpPauli ((γ₂ r / 2 : ℝ) : ℂ) (pauliXOp r) *
            (tl.map fun j ↦ kaufmanExpPauli ((γ₂ j / 2 : ℝ) : ℂ) (pauliXOp j)).prod) =
          (kaufmanExpPauli ((γ₁ r / 2 : ℝ) : ℂ) (pauliXOp r) *
            ((tl.map fun j ↦ kaufmanExpPauli ((γ₁ j / 2 : ℝ) : ℂ) (pauliXOp j)).prod *
              kaufmanExpPauli ((γ₂ r / 2 : ℝ) : ℂ) (pauliXOp r))) *
            (tl.map fun j ↦ kaufmanExpPauli ((γ₂ j / 2 : ℝ) : ℂ) (pauliXOp j)).prod := by
          simp [mul_assoc]
        _ = (kaufmanExpPauli ((γ₁ r / 2 : ℝ) : ℂ) (pauliXOp r) *
              kaufmanExpPauli ((γ₂ r / 2 : ℝ) : ℂ) (pauliXOp r)) *
            ((tl.map fun j ↦ kaufmanExpPauli ((γ₁ j / 2 : ℝ) : ℂ) (pauliXOp j)).prod *
              (tl.map fun j ↦ kaufmanExpPauli ((γ₂ j / 2 : ℝ) : ℂ) (pauliXOp j)).prod) := by
          rw [hcomm.eq]; simp [mul_assoc]
        _ = _ := by
          rw [kaufmanExpPauli_mul_of_sq_eq_one _ _ (kaufman_pauliXOp_mul_self r), ih]
          congr 2; push_cast; ring
  rw [List.ofFn_eq_map, List.ofFn_eq_map, List.ofFn_eq_map]
  exact hlist (List.finRange n)

/-- Zero-angle identity `kaufmanDiagSpin n 0 = 1`. -/
@[simp]
theorem kaufmanDiagSpin_zero (n : ℕ) : kaufmanDiagSpin n (fun _ ↦ 0) = 1 := by
  rw [kaufmanDiagSpin_eq_prod_expPauli]
  have h0 : (fun r : Fin n ↦ kaufmanExpPauli (((0 : ℝ) / 2 : ℝ) : ℂ) (pauliXOp r)) =
      fun _ ↦ 1 := by ext1 r; simp [kaufmanExpPauli_def]
  rw [h0, List.ofFn_const, List.prod_replicate, one_pow]

/-- Inversion law `kaufmanDiagSpin n γ * kaufmanDiagSpin n (-γ) = 1`. -/
theorem kaufmanDiagSpin_mul_neg (n : ℕ) (γ : Fin n → ℝ) :
    kaufmanDiagSpin n γ * kaufmanDiagSpin n (fun r ↦ -γ r) = 1 := by
  rw [kaufmanDiagSpin_mul_add]; simp

/-- Power law `(kaufmanDiagSpin n γ) ^ m = kaufmanDiagSpin n (fun r ↦ m * γ r)`. -/
theorem kaufmanDiagSpin_pow (m n : ℕ) (γ : Fin n → ℝ) :
    (kaufmanDiagSpin n γ) ^ m = kaufmanDiagSpin n (fun r ↦ (m : ℝ) * γ r) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, kaufmanDiagSpin_mul_add]
    congr 1; ext r; push_cast; ring

/-- Half-step inter-row spin operator $V_b^{1/2} = \prod_{r=0}^{n-1} \exp(\frac{i}{2}\bar{b}
\Gamma_{2r}\Gamma_{2r+1}) = \prod_{r=0}^{n-1} \exp(\frac{1}{2}\bar{b} X_r)$. -/
noncomputable def kaufmanVbHalf (n : ℕ) (bDual : ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  kaufmanDiagSpin n (fun _ ↦ bDual)

/-- Definitional expansion of `kaufmanVbHalf`. -/
theorem kaufmanVbHalf_def (n : ℕ) (bDual : ℝ) :
    kaufmanVbHalf n bDual = kaufmanDiagSpin n (fun _ ↦ bDual) := by
  rfl

/-- Symmetrized sector transfer operator $V_0^{\mathrm{spin}, \pm} = V_b^{1/2} V^{a, \pm} V_b^{1/2}$
on `QubitSpace n`. -/
noncomputable def kaufmanV0Spin (n : ℕ) (pos : Bool) (a bDual : ℝ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  kaufmanVbHalf n bDual * kaufmanVaSector n pos a * kaufmanVbHalf n bDual

/-- Definitional expansion of `kaufmanV0Spin`. -/
theorem kaufmanV0Spin_def (n : ℕ) (pos : Bool) (a bDual : ℝ) :
    kaufmanV0Spin n pos a bDual =
      kaufmanVbHalf n bDual * kaufmanVaSector n pos a * kaufmanVbHalf n bDual := by
  rfl

private lemma commute_kaufmanParity_vbHalf (n : ℕ) (bDual : ℝ) :
    Commute (kaufmanParity n) (kaufmanVbHalf n bDual) := by
  unfold kaufmanVbHalf
  rw [kaufmanDiagSpin_eq_prod_expPauli]
  refine Commute.list_prod_right _ _ fun A hA ↦ ?_
  rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩
  rw [kaufmanExpPauli_def]
  refine (Commute.one_right _).smul_right _ |>.add_right (Commute.smul_right ?_ _)
  ext ψ x
  simp only [end_mul_apply, kaufmanParity_apply, pauliXOp_apply]
  refine congrArg (fun z ↦ ψ.ofLp z) (funext fun i ↦ ?_)
  by_cases hir : i = r
  · subst hir; simp
  · simp [bitFlip_ne _ hir]

private lemma commute_kaufmanProj_of_commute_parity {n : ℕ} {A : QubitSpace n →ₗ[ℂ] QubitSpace n}
    (pos : Bool) (hA : Commute (kaufmanParity n) A) :
    Commute (kaufmanProj n pos) A :=
  ((Commute.one_left A).add_left (hA.smul_left _)).smul_left _

/-- **Parity-sector trace decomposition** of the toroidal Ising partition function: for $m \ge 1$,
$n \ge 1$, and $b > 0$ with $\bar{b} = \mathrm{dualCoupling}(b)$,
$$Z_{m,n}(a, b) = (2\sinh 2b)^{mn/2} \Bigl(\mathrm{Tr}\bigl(P^+ (V_0^{\mathrm{spin},+})^m\bigr) +
  \mathrm{Tr}\bigl(P^- (V_0^{\mathrm{spin},-})^m\bigr)\Bigr).$$ -/
theorem trace_kaufmanTransfer_pow_eq_sector_sum {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (torusPartition m n a b : ℂ) =
      (((2 * Real.sinh (2 * b)) ^ ((m * n : ℝ) / 2) : ℝ) : ℂ) *
        (LinearMap.trace ℂ (QubitSpace n)
            (kaufmanProj n true * (kaufmanV0Spin n true a (dualCoupling b)) ^ m) +
          LinearMap.trace ℂ (QubitSpace n)
            (kaufmanProj n false * (kaufmanV0Spin n false a (dualCoupling b)) ^ m)) := by
  let bDual := dualCoupling b
  rw [← trace_kaufmanTransfer_pow_eq_torusPartition hm n a b]
  have hvb : kaufmanVb n b =
      (((2 * Real.sinh (2 * b)) ^ ((n : ℝ) / 2) : ℝ) : ℂ) •
        (kaufmanVbHalf n bDual * kaufmanVbHalf n bDual) := by
    unfold kaufmanVbHalf
    rw [kaufmanDiagSpin_mul_add, kaufmanVb_eq_prod_exp n hb, kaufmanDiagSpin_eq_prod_expPauli]
    congr 2; ext1 r; congr 2
    dsimp only [bDual]; ring
  have hvb_mul_neg : kaufmanVbHalf n bDual * kaufmanVbHalf n (-bDual) = 1 :=
    kaufmanDiagSpin_mul_neg n (fun _ ↦ bDual)
  have hvb_neg_mul : kaufmanVbHalf n (-bDual) * kaufmanVbHalf n bDual = 1 := by
    unfold kaufmanVbHalf
    simpa using kaufmanDiagSpin_mul_neg n (fun _ ↦ -bDual)
  have hproj_pow : ∀ pos : Bool,
      kaufmanProj n pos * (kaufmanTransfer n a b) ^ m =
        (((2 * Real.sinh (2 * b)) ^ ((m * n : ℝ) / 2) : ℝ) : ℂ) •
          (kaufmanProj n pos *
            ((kaufmanVaSector n pos a * (kaufmanVbHalf n bDual * kaufmanVbHalf n bDual)) ^ m)) := by
    intro pos
    have hstep1 : ∀ k : ℕ,
        kaufmanProj n pos * (kaufmanTransfer n a b) ^ k =
          kaufmanProj n pos * (kaufmanVaSector n pos a * kaufmanVb n b) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hcT : Commute (kaufmanProj n pos) (kaufmanTransfer n a b) :=
          commute_kaufmanProj_of_commute_parity pos (commute_kaufmanParity_transfer n a b)
        rw [pow_succ, ← mul_assoc, hcT.pow_right k |>.eq, mul_assoc, kaufmanTransfer_def]
        change (kaufmanTransfer n a b) ^ k *
          (kaufmanProj n pos * (kaufmanVa n a * kaufmanVb n b)) = _
        rw [← mul_assoc (kaufmanProj n pos), kaufmanProj_mul_kaufmanVa hn pos a, mul_assoc,
          ← mul_assoc, ← hcT.pow_right k |>.eq, ih, mul_assoc, ← pow_succ]
    rw [hstep1 m, hvb, mul_smul_comm, smul_pow, mul_smul_comm]
    congr 1
    have hpos_2s : 0 ≤ 2 * Real.sinh (2 * b) := by
      linarith [Real.sinh_pos_iff.mpr (mul_pos two_pos hb)]
    rw [← Complex.ofReal_pow, ← Real.rpow_mul_natCast hpos_2s]
    congr 1; congr 1; ring
  have htrace_conj : ∀ pos : Bool,
      LinearMap.trace ℂ (QubitSpace n)
        (kaufmanProj n pos *
          (kaufmanVaSector n pos a * (kaufmanVbHalf n bDual * kaufmanVbHalf n bDual)) ^ m) =
      LinearMap.trace ℂ (QubitSpace n)
        (kaufmanProj n pos * (kaufmanV0Spin n pos a bDual) ^ m) := by
    intro pos
    have hpow_conj : ∀ k : ℕ,
        kaufmanVbHalf n bDual *
          (kaufmanVaSector n pos a * (kaufmanVbHalf n bDual * kaufmanVbHalf n bDual)) ^ k *
          kaufmanVbHalf n (-bDual) =
        (kaufmanV0Spin n pos a bDual) ^ k := by
      intro k
      induction k with
      | zero => simp [hvb_mul_neg]
      | succ k ih =>
        rw [pow_succ, pow_succ, ← ih]
        unfold kaufmanV0Spin
        calc kaufmanVbHalf n bDual *
              ((kaufmanVaSector n pos a * (kaufmanVbHalf n bDual * kaufmanVbHalf n bDual)) ^ k *
                (kaufmanVaSector n pos a * (kaufmanVbHalf n bDual * kaufmanVbHalf n bDual))) *
              kaufmanVbHalf n (-bDual) =
            kaufmanVbHalf n bDual *
              (kaufmanVaSector n pos a * (kaufmanVbHalf n bDual * kaufmanVbHalf n bDual)) ^ k *
              1 * kaufmanVaSector n pos a * kaufmanVbHalf n bDual *
              (kaufmanVbHalf n bDual * kaufmanVbHalf n (-bDual)) := by simp [mul_assoc]
          _ = kaufmanVbHalf n bDual *
              (kaufmanVaSector n pos a * (kaufmanVbHalf n bDual * kaufmanVbHalf n bDual)) ^ k *
              (kaufmanVbHalf n (-bDual) * kaufmanVbHalf n bDual) *
              kaufmanVaSector n pos a * kaufmanVbHalf n bDual * 1 := by
            rw [hvb_neg_mul, hvb_mul_neg]
          _ = _ := by simp [mul_assoc]
    have hc_vb : Commute (kaufmanVbHalf n bDual) (kaufmanProj n pos) :=
      (commute_kaufmanProj_of_commute_parity pos (commute_kaufmanParity_vbHalf n bDual)).symm
    rw [← hpow_conj m]
    calc _ = LinearMap.trace ℂ (QubitSpace n)
          ((kaufmanVbHalf n (-bDual) * kaufmanVbHalf n bDual) *
            (kaufmanProj n pos *
              (kaufmanVaSector n pos a *
                (kaufmanVbHalf n bDual * kaufmanVbHalf n bDual)) ^ m)) := by
          rw [hvb_neg_mul, one_mul]
      _ = LinearMap.trace ℂ (QubitSpace n)
          (kaufmanVbHalf n (-bDual) *
            (kaufmanVbHalf n bDual *
              (kaufmanProj n pos *
                (kaufmanVaSector n pos a *
                  (kaufmanVbHalf n bDual * kaufmanVbHalf n bDual)) ^ m))) := by simp [mul_assoc]
      _ = LinearMap.trace ℂ (QubitSpace n)
          ((kaufmanVbHalf n bDual *
            (kaufmanProj n pos *
              (kaufmanVaSector n pos a *
                (kaufmanVbHalf n bDual * kaufmanVbHalf n bDual)) ^ m)) *
            kaufmanVbHalf n (-bDual)) := LinearMap.trace_mul_comm ℂ _ _
      _ = _ := by rw [← mul_assoc (kaufmanVbHalf n bDual), hc_vb.eq]; simp [mul_assoc]
  calc LinearMap.trace ℂ (QubitSpace n) ((kaufmanTransfer n a b) ^ m) =
      LinearMap.trace ℂ (QubitSpace n)
        ((kaufmanProj n true + kaufmanProj n false) * (kaufmanTransfer n a b) ^ m) := by
        rw [kaufmanProj_add, one_mul]
    _ = LinearMap.trace ℂ (QubitSpace n) (kaufmanProj n true * (kaufmanTransfer n a b) ^ m) +
          LinearMap.trace ℂ (QubitSpace n) (kaufmanProj n false * (kaufmanTransfer n a b) ^ m) := by
        rw [add_mul, map_add]
    _ = _ := by
        rw [hproj_pow true, hproj_pow false, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          ← mul_add, htrace_conj true, htrace_conj false]

/-! ### 3. Diagonal Spin Representative & Even-Sign Sum Identity (L4313–4346, L4558–4565) -/

/-- Basis-change diagonalization $g S(K) g = \Lambda$ into products of
$\exp(\frac{1}{2}\gamma_r Z_r)$. -/
theorem kaufmanBasisChange_conj_diagSpin (n : ℕ) (γ : Fin n → ℝ) :
    kaufmanBasisChange n * kaufmanDiagSpin n γ * kaufmanBasisChange n =
      (List.ofFn fun r : Fin n ↦ kaufmanExpPauli ((γ r / 2 : ℝ) : ℂ) (pauliZOp r)).prod := by
  rw [kaufmanDiagSpin_eq_prod_expPauli, List.ofFn_eq_map, List.ofFn_eq_map,
    conj_list_prod (kaufmanBasisChange_mul_self n), List.map_map]
  refine congrArg List.prod (List.map_congr_left fun r _ ↦ ?_)
  dsimp only [Function.comp_def]
  rw [kaufmanExpPauli_def, kaufmanExpPauli_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    mul_one, kaufmanBasisChange_mul_self, mul_smul_comm, smul_mul_assoc,
    kaufmanBasisChange_conj_pauliXOp]

/-- **Even-sign eigenvalue sum identity**: summing
$\exp\bigl(\frac{m}{2}\sum_{r=0}^{n-1} \sigma_r \gamma_r\bigr)$ over all sign tuples
$\sigma \in \{\pm 1\}^n$ with an even number of minus signs yields
$\frac{1}{2}\bigl(\prod_r 2\cosh(\frac{m}{2}\gamma_r) + \prod_r 2\sinh(\frac{m}{2}\gamma_r)
\bigr)$. -/
theorem evenSignSum_eq_cosh_add_sinh (m n : ℕ) (γ : Fin n → ℝ) :
    (∑ σ : {σ : Fin n → Bool // Even (Finset.univ.filter (fun i ↦ σ i = false)).card},
      Real.exp (((m : ℝ) / 2) * ∑ r : Fin n, isingSpin (σ.1 r) * γ r)) =
      (1 / 2 : ℝ) * (∏ r : Fin n, (2 * Real.cosh (((m : ℝ) / 2) * γ r)) +
        ∏ r : Fin n, (2 * Real.sinh (((m : ℝ) / 2) * γ r))) := by
  classical
  let α : Fin n → ℝ := fun r ↦ ((m : ℝ) / 2) * γ r
  have hprod_spin : ∀ σ : Fin n → Bool,
      ∏ r : Fin n, isingSpin (σ r) =
        if Even (Finset.univ.filter (fun i : Fin n ↦ σ i = false)).card then 1 else -1 := by
    intro σ
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ σ i = false)]
    have hF : (∏ x ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = false), isingSpin (σ x)) =
        (-1 : ℝ) ^ (Finset.univ.filter (fun i : Fin n ↦ σ i = false)).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [(Finset.mem_filter.mp hi).2]
    have hT : (∏ x ∈ Finset.univ.filter (fun i : Fin n ↦ ¬σ i = false), isingSpin (σ x)) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have h : σ i = true := by cases hσ : σ i <;> simp_all
      simp [h]
    rw [hF, hT, mul_one]
    split_ifs with he
    · exact he.neg_one_pow
    · exact (Nat.not_even_iff_odd.mp he).neg_one_pow
  have hsub :
      (∑ σ : {σ : Fin n → Bool // Even (Finset.univ.filter (fun i ↦ σ i = false)).card},
        Real.exp (((m : ℝ) / 2) * ∑ r : Fin n, isingSpin (σ.1 r) * γ r)) =
      ∑ σ : Fin n → Bool,
        (1 / 2 : ℝ) * (1 + ∏ r : Fin n, isingSpin (σ r)) *
          ∏ r : Fin n, Real.exp (isingSpin (σ r) * α r) := by
    let S : Finset (Fin n → Bool) :=
      Finset.univ.filter fun σ : Fin n → Bool ↦
        Even (Finset.univ.filter (fun i : Fin n ↦ σ i = false)).card
    let eS : {σ : Fin n → Bool // Even (Finset.univ.filter (fun i ↦ σ i = false)).card} ≃ S :=
      Equiv.subtypeEquivRight fun σ ↦ by simp [S]
    rw [Fintype.sum_equiv eS
        (fun σ : {σ : Fin n → Bool // Even (Finset.univ.filter (fun i ↦ σ i = false)).card} ↦
          Real.exp (((m : ℝ) / 2) * ∑ r : Fin n, isingSpin (σ.1 r) * γ r))
        (fun σ : S ↦
          Real.exp (((m : ℝ) / 2) * ∑ r : Fin n, isingSpin (σ.1 r) * γ r))
        (fun _ ↦ rfl),
      Finset.sum_coe_sort S (fun σ ↦
        Real.exp (((m : ℝ) / 2) * ∑ r : Fin n, isingSpin (σ r) * γ r)),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hprod_spin σ]
    have hexp : Real.exp (((m : ℝ) / 2) * ∑ r : Fin n, isingSpin (σ r) * γ r) =
        ∏ r : Fin n, Real.exp (isingSpin (σ r) * α r) := by
      rw [← Real.exp_sum, Finset.mul_sum]
      refine congrArg Real.exp (Finset.sum_congr rfl fun r _ ↦ ?_)
      dsimp only [α]; ring
    rw [hexp]
    split_ifs <;> ring
  rw [hsub]
  have hsplit : ∀ σ : Fin n → Bool,
      (1 / 2 : ℝ) * (1 + ∏ r : Fin n, isingSpin (σ r)) *
        ∏ r : Fin n, Real.exp (isingSpin (σ r) * α r) =
      (1 / 2 : ℝ) * (∏ r : Fin n, Real.exp (isingSpin (σ r) * α r) +
        ∏ r : Fin n, (isingSpin (σ r) * Real.exp (isingSpin (σ r) * α r))) := fun σ ↦ by
    rw [Finset.prod_mul_distrib]; ring
  simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  have hcosh_prod :
      (∑ σ : Fin n → Bool, ∏ r : Fin n, Real.exp (isingSpin (σ r) * α r)) =
        ∏ r : Fin n, (2 * Real.cosh (α r)) := by
    rw [(Fintype.prod_sum fun (r : Fin n) (b : Bool) ↦ Real.exp (isingSpin b * α r)).symm]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Fintype.sum_bool, isingSpin_true, isingSpin_false, one_mul, neg_one_mul, Real.cosh_eq]
    ring
  have hsinh_prod :
      (∑ σ : Fin n → Bool, ∏ r : Fin n, (isingSpin (σ r) * Real.exp (isingSpin (σ r) * α r))) =
        ∏ r : Fin n, (2 * Real.sinh (α r)) := by
    rw [(Fintype.prod_sum fun (r : Fin n) (b : Bool) ↦
      isingSpin b * Real.exp (isingSpin b * α r)).symm]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Fintype.sum_bool, isingSpin_true, isingSpin_false, one_mul, one_mul, neg_one_mul,
      neg_one_mul, Real.sinh_eq]
    ring
  rw [hcosh_prod, hsinh_prod]

private lemma list_expPauliZ_apply {n : ℕ} (θ : Fin n → ℝ) :
    ∀ (l : List (Fin n)) (ψ : QubitSpace n) (x : Fin n → Bool),
      (((l.map fun r ↦ kaufmanExpPauli ((θ r : ℝ) : ℂ) (pauliZOp r)).prod) ψ).ofLp x =
        ((l.map fun r ↦ Real.exp (bitSpin (x r) * θ r)).prod : ℂ) * ψ.ofLp x
  | [], ψ, x => by simp
  | r :: tl, ψ, x => by
    rw [List.map_cons, List.prod_cons, end_mul_apply, kaufmanExpPauli_def, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, end_one_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.smul_apply, smul_eq_mul, smul_eq_mul, pauliZOp_apply, list_expPauliZ_apply θ tl,
      List.map_cons, List.prod_cons, Complex.ofReal_mul]
    have hsite : Complex.cosh (θ r : ℂ) + Complex.sinh (θ r : ℂ) * (bitSpin (x r) : ℂ) =
        (Real.exp (bitSpin (x r) * θ r) : ℂ) := by
      rw [← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
      cases hxr : x r <;> simp [Real.cosh_eq, Real.sinh_eq] <;> ring
    linear_combination ((tl.map fun j ↦ Real.exp (bitSpin (x j) * θ j)).prod : ℂ) *
      ψ.ofLp x * hsite

/-- Trace of $\frac{1}{2}(1 + s U_X) S(K)^m$ for any parity sign $s \in \mathbb{C}$. -/
theorem trace_parityLinear_mul_kaufmanDiagSpin_pow (m n : ℕ) (s : ℂ) (γ : Fin n → ℝ) :
    LinearMap.trace ℂ (QubitSpace n)
      (((2⁻¹ : ℂ) • (1 + s • kaufmanParity n)) * (kaufmanDiagSpin n γ) ^ m) =
      (2⁻¹ : ℂ) * (∏ r : Fin n, (2 * Real.cosh (((m : ℝ) / 2) * γ r) : ℂ) +
        s * ∏ r : Fin n, (2 * Real.sinh (((m : ℝ) / 2) * γ r) : ℂ)) := by
  rw [kaufmanDiagSpin_pow]
  let α : Fin n → ℝ := fun r ↦ ((m : ℝ) / 2) * γ r
  let Λ : QubitSpace n →ₗ[ℂ] QubitSpace n :=
    (List.ofFn fun r : Fin n ↦ kaufmanExpPauli ((α r : ℝ) : ℂ) (pauliZOp r)).prod
  have hconj_diag : kaufmanBasisChange n * kaufmanDiagSpin n (fun r ↦ (m : ℝ) * γ r) *
      kaufmanBasisChange n = Λ := by
    rw [kaufmanBasisChange_conj_diagSpin]
    refine congrArg List.prod (congrArg List.ofFn (funext fun r ↦ ?_))
    dsimp only [α]; congr 2; ring
  have hΛ_apply : ∀ (ψ : QubitSpace n) (x : Fin n → Bool),
      (Λ ψ).ofLp x = ((∏ r : Fin n, Real.exp (bitSpin (x r) * α r) : ℝ) : ℂ) * ψ.ofLp x := by
    intro ψ x
    dsimp only [Λ]
    rw [List.ofFn_eq_map, list_expPauliZ_apply, ← List.ofFn_eq_map, Fin.prod_ofFn]
  have htr1 : LinearMap.trace ℂ (QubitSpace n) (kaufmanDiagSpin n (fun r ↦ (m : ℝ) * γ r)) =
      ∏ r : Fin n, (2 * Real.cosh (α r) : ℂ) := by
    have hcyc : LinearMap.trace ℂ (QubitSpace n) (kaufmanDiagSpin n (fun r ↦ (m : ℝ) * γ r)) =
        LinearMap.trace ℂ (QubitSpace n) Λ := by
      rw [← hconj_diag, LinearMap.trace_mul_comm, ← mul_assoc, kaufmanBasisChange_mul_self,
        one_mul]
    rw [hcyc, trace_qubitSpace_eq_sum_ket]
    have hdiag : ∀ x : Fin n → Bool,
        (Λ (ket x)).ofLp x = ((∏ r : Fin n, Real.exp (bitSpin (x r) * α r) : ℝ) : ℂ) := fun x ↦ by
      rw [hΛ_apply, ket_apply]; simp
    simp_rw [hdiag]
    rw [← Complex.ofReal_sum,
      (Fintype.prod_sum fun (r : Fin n) (b : Bool) ↦ Real.exp (bitSpin b * α r)).symm,
      Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Fintype.sum_bool, bitSpin_true, bitSpin_false, neg_one_mul, one_mul, Real.cosh_eq]
    push_cast; ring
  have htrU : LinearMap.trace ℂ (QubitSpace n)
      (kaufmanParity n * kaufmanDiagSpin n (fun r ↦ (m : ℝ) * γ r)) =
      ∏ r : Fin n, (2 * Real.sinh (α r) : ℂ) := by
    have hcyc : LinearMap.trace ℂ (QubitSpace n)
        (kaufmanParity n * kaufmanDiagSpin n (fun r ↦ (m : ℝ) * γ r)) =
        LinearMap.trace ℂ (QubitSpace n) (kaufmanParityZ n * Λ) := by
      rw [← kaufmanBasisChange_conj_parity, ← hconj_diag,
        ← conj_mul (kaufmanBasisChange_mul_self n),
        LinearMap.trace_mul_comm ℂ
          (kaufmanBasisChange n * (kaufmanParity n * kaufmanDiagSpin n (fun r ↦ (m : ℝ) * γ r))),
        ← mul_assoc, kaufmanBasisChange_mul_self, one_mul]
    rw [hcyc, trace_qubitSpace_eq_sum_ket]
    have hpΛ : ∀ x : Fin n → Bool,
        ((kaufmanParityZ n * Λ) (ket x)).ofLp x =
          ((∏ r : Fin n, (bitSpin (x r) * Real.exp (bitSpin (x r) * α r)) : ℝ) : ℂ) := by
      intro x
      rw [end_mul_apply, kaufmanParityZ_apply, hΛ_apply, ket_apply]
      simp only [↓reduceIte, mul_one, ← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
    simp_rw [hpΛ]
    rw [← Complex.ofReal_sum,
      (Fintype.prod_sum fun (r : Fin n) (b : Bool) ↦ bitSpin b * Real.exp (bitSpin b * α r)).symm,
      Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Fintype.sum_bool, bitSpin_true, bitSpin_false, neg_one_mul, neg_one_mul, one_mul, one_mul,
      Real.sinh_eq]
    push_cast; ring
  rw [smul_mul_assoc, add_mul, one_mul, smul_mul_assoc, map_smul, map_add, map_smul,
    smul_eq_mul, smul_eq_mul, htr1, htrU]

end Papers.arxiv_2504_09661
