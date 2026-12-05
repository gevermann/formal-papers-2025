module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadav Kohen, "A Linear Representation for
   Constant Term Sequences mod $p^a$ with Applications to Uniform Recurrence", arXiv:2503.21988,
   https://arxiv.org/abs/2503.21988. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21988.PrimeDichotomy
public import Papers.arxiv_2503_21988.PrimePowerReduction

/-!
# Prime-Power Linear Recurrence Dichotomy, Sliding-Window Closure, and Recurrence

This module completes Section 5 of *A Linear Representation for Constant Term Sequences mod $p^a$
with Applications to Uniform Recurrence* (Theorem `\ref{main_power}`, Corollary
`\ref{combinations_power}`, Lemma `\ref{zero_density_power}`, Proposition
`\ref{v0_appears_power}`, and the prime-power recurrence proposition):

1. **Block-substitution permanence (`blockSubst_isLinearlyRecurrentOneSided`,
   `blockSubst_isRecurrentOneSided`)**: encoding fixed-stride block expansion
   $\iota(\mathrm{code}_{P, Q}(\tilde{\alpha}))$
   ($n \mapsto g(\tilde{\alpha}(\lfloor n / M \rfloor), n \bmod M)$) preserves both linear
   recurrence and recurrence.
2. **Prime-power zero-density and return-to-$V(0)$ lemmas**:
   - `hasAsymptoticDensity_one_tildeLaurent_mod_prime_pow` (Lemma `\ref{zero_density_power}`):
     when $\tilde{P}^p = \tilde{P}(\mathbf{x}^p)$ over $\mathbb{Z}/p^a\mathbb{Z}$ and
     $p \mid \mathrm{ct}[\tilde{P}^{n_0}]$, both $\tilde{V}(n)$ and $\mathrm{ct}[\tilde{P}^n Q]$
     vanish with asymptotic natural density $1$.
   - `exists_v0_mem_iterate_rzMorphism_tildeLaurent` (Proposition `\ref{v0_appears_power}`):
     uniform $t_0$ such that $\tilde{V}(0)$ appears in $\tilde{\sigma}^{t_0}(\tilde{V}(n))$
     whenever $p \nmid \mathrm{ct}[\tilde{P}^n]$.
3. **Theorem `\ref{main_power}`**:
   - `isLinearlyRecurrentOneSided_constantTerm_mod_prime_pow_of_forall_not_dvd`: if
     $p \nmid \mathrm{ct}[P^n]$ for all $n \in \mathbb{N}$, then
     $\mathrm{ct}[P^n Q] \bmod p^a$ is linearly recurrent for every $Q$ and every $a \ge 1$.
   - `hasAsymptoticDensity_one_constantTerm_mod_prime_pow`: if $p \mid \mathrm{ct}[P^{n_0}]$ for
     some $n_0$, then $\mathrm{ct}[P^n Q] \bmod p^a$ equals $0$ with asymptotic density $1$ for
     every $Q$ and every $a \ge 1$.
   - `constantTerm_mod_prime_pow_dichotomy` and
     `isLinearlyRecurrentOneSided_constantTerm_mod_prime_pow_iff`.
4. **Corollary `\ref{combinations_power}` and prime-power recurrence**:
   sliding-window and linear-combination extensions modulo $p^a$, together with
   `isRecurrentOneSided_constantTerm_mod_prime_pow`.

## Main declarations

* `ConstantTermSeq.blockSubst_isLinearlyRecurrentOneSided`,
  `ConstantTermSeq.blockSubst_isRecurrentOneSided`.
* `ConstantTermSeq.hasAsymptoticDensity_one_tildeLaurent_stateVec`,
  `ConstantTermSeq.hasAsymptoticDensity_one_tildeLaurent_mod_prime_pow`,
  `ConstantTermSeq.exists_v0_mem_iterate_rzMorphism_tildeLaurent`.
* `ConstantTermSeq.isLinearlyRecurrentOneSided_constantTerm_mod_prime_pow_of_forall_not_dvd`,
  `ConstantTermSeq.hasAsymptoticDensity_one_constantTerm_mod_prime_pow`,
  `ConstantTermSeq.not_isUniformlyRecurrentOneSided_constantTerm_mod_prime_pow`,
  `ConstantTermSeq.constantTerm_mod_prime_pow_dichotomy`,
  `ConstantTermSeq.isLinearlyRecurrentOneSided_constantTerm_mod_prime_pow_iff`.
* `ConstantTermSeq.isLinearlyRecurrentOneSided_window_constantTerm_mod_prime_pow_of_forall_not_dvd`,
  `ConstantTermSeq.hasAsymptoticDensity_one_window_constantTerm_mod_prime_pow`,
  `ConstantTermSeq.isLinearlyRecurrentOneSided_window_constantTerm_mod_prime_pow_iff`,
  and linear-combination specializations modulo $p^a$.
* `ConstantTermSeq.isRecurrentOneSided_constantTerm_mod_prime_pow`.

## Source correspondence

`LinRepForConstantTerms.tex` (Section 5, lines 336–382):
- `\label{zero_density_power}`: `ConstantTermSeq.hasAsymptoticDensity_one_tildeLaurent_stateVec`,
  `ConstantTermSeq.hasAsymptoticDensity_one_tildeLaurent_mod_prime_pow`.
- `\label{v0_appears_power}`: `ConstantTermSeq.exists_v0_mem_iterate_rzMorphism_tildeLaurent`.
- `\label{main_power}`:
  `ConstantTermSeq.isLinearlyRecurrentOneSided_constantTerm_mod_prime_pow_of_forall_not_dvd`,
  `ConstantTermSeq.hasAsymptoticDensity_one_constantTerm_mod_prime_pow`,
  `ConstantTermSeq.not_isUniformlyRecurrentOneSided_constantTerm_mod_prime_pow`,
  `ConstantTermSeq.constantTerm_mod_prime_pow_dichotomy`,
  `ConstantTermSeq.isLinearlyRecurrentOneSided_constantTerm_mod_prime_pow_iff`.
- `\label{combinations_power}`:
  `ConstantTermSeq.isLinearlyRecurrentOneSided_window_constantTerm_mod_prime_pow_of_forall_not_dvd`,
  `ConstantTermSeq.hasAsymptoticDensity_one_window_constantTerm_mod_prime_pow`,
  `ConstantTermSeq.isLinearlyRecurrentOneSided_window_constantTerm_mod_prime_pow_iff`,
  and linear-combination specializations.
- Prime-power recurrence proposition (line 379):
  `ConstantTermSeq.isRecurrentOneSided_constantTerm_mod_prime_pow`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter ProbabilityTheory

namespace Papers.arxiv_2503_21988

namespace ConstantTermSeq

/-! ### 1. Block-Substitution Permanence for Linear Recurrence and Recurrence -/

section BlockSubst

private lemma hasAsymptoticDensity_one_of_subset {U S : Set ℕ} (hUS : U ⊆ S)
    (hU : HasAsymptoticDensity U 1) : HasAsymptoticDensity S 1 := by
  rw [hasAsymptoticDensity_iff, Metric.tendsto_atTop] at hU ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hU ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN n hn
  have hle₁ : natInitialDensity U n ≤ natInitialDensity S n := natInitialDensity_mono_set hUS n
  have hle₂ : natInitialDensity S n ≤ 1 := natInitialDensity_le_one S n
  rw [Real.dist_eq, abs_lt] at h1 ⊢
  constructor <;> linarith

private lemma infSlice_blockSubst_eq {β γ : Type*} {M : ℕ} (hM : 0 < M)
    (v : ℕ → β) (g : β → Fin M → γ) {i₀ L : ℕ} (hL : 1 ≤ L)
    {q : ℕ}
    (hq : InfiniteWord.infSlice v q ((i₀ + L - 1) / M - i₀ / M + 1) =
      InfiniteWord.infSlice v (i₀ / M) ((i₀ + L - 1) / M - i₀ / M + 1)) :
    let w : ℕ → γ := fun n ↦ g (v (n / M)) ⟨n % M, Nat.mod_lt n hM⟩
    InfiniteWord.infSlice w (M * q + i₀ % M) L = InfiniteWord.infSlice w i₀ L := by
  intro w
  refine List.ext_getElem (by simp) fun t ht₁ ht₂ ↦ ?_
  rw [InfiniteWord.length_infSlice] at ht₁
  rw [InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice]
  have h1 : (M * q + i₀ % M + t) / M = q + (i₀ % M + t) / M := by
    rw [show M * q + i₀ % M + t = (i₀ % M + t) + M * q by ring,
      Nat.add_mul_div_left _ _ hM]
    omega
  have h2 : (i₀ + t) / M = i₀ / M + (i₀ % M + t) / M := by
    have hi : M * (i₀ / M) + i₀ % M = i₀ := Nat.div_add_mod i₀ M
    conv_lhs => rw [← hi, show M * (i₀ / M) + i₀ % M + t = (i₀ % M + t) + M * (i₀ / M) by ring,
      Nat.add_mul_div_left _ _ hM]
    omega
  have h3 : (M * q + i₀ % M + t) % M = (i₀ + t) % M := by
    have hi : M * (i₀ / M) + i₀ % M = i₀ := Nat.div_add_mod i₀ M
    conv_rhs => rw [← hi, show M * (i₀ / M) + i₀ % M + t = (i₀ % M + t) + M * (i₀ / M) by ring]
    rw [show M * q + i₀ % M + t = (i₀ % M + t) + M * q by ring,
      Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
  have hidx_lt : (i₀ % M + t) / M < (i₀ + L - 1) / M - i₀ / M + 1 := by
    have hle : i₀ + t ≤ i₀ + L - 1 := by omega
    have hdiv_le : (i₀ + t) / M ≤ (i₀ + L - 1) / M := Nat.div_le_div_right hle
    omega
  have hv_eq : v (q + (i₀ % M + t) / M) = v (i₀ / M + (i₀ % M + t) / M) := by
    have hlen_lt : (i₀ % M + t) / M <
        (InfiniteWord.infSlice v q ((i₀ + L - 1) / M - i₀ / M + 1)).length := by
      rw [InfiniteWord.length_infSlice]
      exact hidx_lt
    have hget := congrArg (fun l : List β ↦ l[(i₀ % M + t) / M]?) hq
    rw [List.getElem?_eq_getElem hlen_lt,
      List.getElem?_eq_getElem (by rw [InfiniteWord.length_infSlice]; exact hidx_lt),
      InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice] at hget
    exact Option.some.inj hget
  dsimp only [w]
  simp only [h1, h2, h3, hv_eq]

/-- **Block-substitution closure for linear recurrence**: if `v : ℕ → β` is linearly recurrent
and `0 < M`, then expanding each letter `v q` into a block `(g (v q) 0, ..., g (v q) (M - 1))`
produces a linearly recurrent word. -/
theorem blockSubst_isLinearlyRecurrentOneSided {β γ : Type*} {M : ℕ} (hM : 0 < M)
    {v : ℕ → β} (hv : InfiniteWord.IsLinearlyRecurrentOneSided v) (g : β → Fin M → γ) :
    InfiniteWord.IsLinearlyRecurrentOneSided
      fun n ↦ g (v (n / M)) ⟨n % M, Nat.mod_lt n hM⟩ := by
  let w : ℕ → γ := fun n ↦ g (v (n / M)) ⟨n % M, Nat.mod_lt n hM⟩
  obtain ⟨K, hK, hlin⟩ := hv
  refine ⟨2 * M * K + 2 * M + 1, by positivity, fun u hu hne j ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := hu
  have hL : 1 ≤ u.length := List.length_pos_of_ne_nil hne
  let L' : ℕ := (i₀ + u.length - 1) / M - i₀ / M + 1
  have hL'_pos : 0 < L' := by omega
  have hL'_ne : InfiniteWord.infSlice v (i₀ / M) L' ≠ [] :=
    List.ne_nil_of_length_pos (by simp [hL'_pos])
  have hM_le_Mul : M ≤ M * u.length := by simpa using Nat.mul_le_mul_left M hL
  have hL_le_Mul : u.length ≤ M * u.length := by simpa using Nat.mul_le_mul_right u.length hM
  have hL'_le : L' ≤ u.length + 1 := by
    have hbound : i₀ + u.length - 1 < M * (i₀ / M + u.length + 1) := by
      have h1 : i₀ < M * (i₀ / M + 1) := Nat.lt_mul_div_succ i₀ hM
      calc
        i₀ + u.length - 1 < i₀ + M * u.length := by omega
        _ < M * (i₀ / M + 1) + M * u.length := Nat.add_lt_add_right h1 _
        _ = M * (i₀ / M + u.length + 1) := by ring
    have hdiv_lt : (i₀ + u.length - 1) / M < i₀ / M + u.length + 1 :=
      Nat.div_lt_of_lt_mul hbound
    omega
  obtain ⟨q, hq_ge, hq_le, hq_eq⟩ :=
    hlin (InfiniteWord.infSlice v (i₀ / M) L') ⟨i₀ / M, by simp⟩ hL'_ne (j / M + 1)
  rw [InfiniteWord.length_infSlice] at hq_le hq_eq
  refine ⟨M * q + i₀ % M, ?_, ?_, ?_⟩
  · have h1 : j < M * (j / M + 1) := Nat.lt_mul_div_succ j hM
    have h2 : M * (j / M + 1) ≤ M * q := Nat.mul_le_mul_left M hq_ge
    omega
  · have h1 : M * (q + L') ≤ M * (j / M + 1 + K * L') := Nat.mul_le_mul_left M hq_le
    have h2 : M * (j / M) ≤ j := Nat.mul_div_le j M
    have h3 : i₀ % M < M := Nat.mod_lt i₀ hM
    have hM_le_ML' : M ≤ M * L' := by simpa using Nat.mul_le_mul_left M hL'_pos
    have h6 : M * K * L' ≤ M * K * u.length + M * K := by
      calc
        M * K * L' ≤ M * K * (u.length + 1) := Nat.mul_le_mul_left (M * K) hL'_le
        _ = M * K * u.length + M * K := by ring
    have hMK_le : M * K ≤ M * K * u.length := by
      simpa using Nat.mul_le_mul_left (M * K) hL
    calc
      M * q + i₀ % M + u.length ≤ M * q + M + M * u.length := by omega
      _ ≤ M * q + M * L' + M * u.length := by omega
      _ = M * (q + L') + M * u.length := by ring
      _ ≤ M * (j / M + 1 + K * L') + M * u.length := Nat.add_le_add_right h1 _
      _ = M * (j / M) + M + M * K * L' + M * u.length := by ring
      _ ≤ j + M * u.length + (M * K * u.length + M * K) + M * u.length := by omega
      _ ≤ j + (2 * M * K + 2 * M + 1) * u.length := by
        have hring : (2 * M * K + 2 * M + 1) * u.length =
            M * K * u.length + M * K * u.length + 2 * (M * u.length) + u.length := by ring
        omega
  · exact (infSlice_blockSubst_eq hM v g hL hq_eq).trans hi₀

/-- **Block-substitution closure for recurrence**: if `v : ℕ → β` is recurrent and `0 < M`, then
expanding each letter `v q` into a block `(g (v q) 0, ..., g (v q) (M - 1))` produces a recurrent
word. -/
theorem blockSubst_isRecurrentOneSided {β γ : Type*} {M : ℕ} (hM : 0 < M)
    {v : ℕ → β} (hv : InfiniteWord.IsRecurrentOneSided v) (g : β → Fin M → γ) :
    InfiniteWord.IsRecurrentOneSided
      fun n ↦ g (v (n / M)) ⟨n % M, Nat.mod_lt n hM⟩ := by
  let w : ℕ → γ := fun n ↦ g (v (n / M)) ⟨n % M, Nat.mod_lt n hM⟩
  rw [InfiniteWord.isRecurrentOneSided_iff_exists_gt]
  intro u hu
  rcases eq_or_ne u [] with rfl | hne
  · exact ⟨1, Nat.one_pos, rfl⟩
  · obtain ⟨i₀, hi₀⟩ := hu
    have hL : 1 ≤ u.length := List.length_pos_of_ne_nil hne
    let L' : ℕ := (i₀ + u.length - 1) / M - i₀ / M + 1
    obtain ⟨q, hq_pos, hq_eq⟩ :=
      InfiniteWord.isRecurrentOneSided_iff_exists_gt.mp hv
        (InfiniteWord.infSlice v (i₀ / M) L') ⟨i₀ / M, by simp⟩
    rw [InfiniteWord.length_infSlice] at hq_eq
    refine ⟨M * q + i₀ % M, ?_, (infSlice_blockSubst_eq hM v g hL hq_eq).trans hi₀⟩
    have h1 : M * 1 ≤ M * q := Nat.mul_le_mul_left M hq_pos
    omega

end BlockSubst

/-! ### 2. Lemma `\ref{zero_density_power}` and Proposition `\ref{v0_appears_power}` -/

section PrimePowerEngines

private lemma zmod_prime_pow_cast_eq_zero_iff {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (x : ZMod (p ^ a)) :
    ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p) x = 0 ↔ (p : ℤ) ∣ x.val := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcast : ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p) x =
      (x.val : ZMod p) := by simp
  rw [hcast, ZMod.natCast_eq_zero_iff]
  exact Int.ofNat_dvd.symm

private lemma zmod_prime_pow_pow_eq_zero_of_cast_eq_zero {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    {x : ZMod (p ^ a)}
    (hx : ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p) x = 0) :
    x ^ a = 0 := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have hdvd : p ∣ x.val := Int.natCast_dvd.mp ((zmod_prime_pow_cast_eq_zero_iff hp ha x).mp hx)
  obtain ⟨q, hq⟩ := hdvd
  have hval : x = (p : ZMod (p ^ a)) * (q : ZMod (p ^ a)) := by
    rw [← ZMod.natCast_zmod_val x, hq, Nat.cast_mul]
  rw [hval, mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

private lemma zmod_prime_pow_isUnit_of_cast_ne_zero {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    {x : ZMod (p ^ a)}
    (hx : ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p) x ≠ 0) :
    IsUnit x := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have hndvd : ¬ p ∣ x.val := fun hdvd ↦
    hx ((zmod_prime_pow_cast_eq_zero_iff hp ha x).mpr (Int.natCast_dvd.mpr hdvd))
  have hcop : Nat.Coprime (p ^ a) x.val := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left a
  rw [← ZMod.natCast_zmod_val x]
  exact (ZMod.isUnit_iff_coprime x.val (p ^ a)).mpr hcop.symm

/-- **Lemma `\ref{zero_density_power}` (state-vector form)**: over `ZMod (p ^ a)` (`p` prime,
`a ≥ 1`), if `P ^ p = expandVars p P`, `laurentDeg P - 1 ≤ m`, and
`p ∣ constantTerm (P ^ n₀)`, then `rzStateVec P m n` vanishes with asymptotic density `1`. -/
theorem hasAsymptoticDensity_one_tildeLaurent_stateVec {r p a m : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (P : AddMonoidAlgebra (ZMod (p ^ a)) (Fin r → ℤ))
    (hFrob : P ^ p = expandVars p P) (hP : laurentDeg P - 1 ≤ m) {n₀ : ℕ}
    (hn₀ : ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
      (constantTerm (P ^ n₀)) = 0) :
    HasAsymptoticDensity {n | rzStateVec P m n = 0} 1 := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  exact hasAsymptoticDensity_one_rzStateVec_of_nilpotent hp hFrob hP
    ⟨n₀, a, by omega, zmod_prime_pow_pow_eq_zero_of_cast_eq_zero hp ha hn₀⟩

/-- **Lemma `\ref{zero_density_power}`**: over `ZMod (p ^ a)` (`p` prime, `a ≥ 1`), if
`P ^ p = expandVars p P` and `p ∣ constantTerm (P ^ n₀)`, then
`n ↦ constantTerm (P ^ n * Q)` equals `0` with asymptotic density `1` for every `Q`. -/
theorem hasAsymptoticDensity_one_tildeLaurent_mod_prime_pow {r p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (P Q : AddMonoidAlgebra (ZMod (p ^ a)) (Fin r → ℤ))
    (hFrob : P ^ p = expandVars p P) {n₀ : ℕ}
    (hn₀ : ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
      (constantTerm (P ^ n₀)) = 0) :
    HasAsymptoticDensity {n | constantTerm (P ^ n * Q) = 0} 1 := by
  have hS := hasAsymptoticDensity_one_tildeLaurent_stateVec
    (m := max (laurentDeg P - 1) (laurentDeg Q)) hp ha P hFrob (le_max_left _ _) hn₀
  refine hasAsymptoticDensity_one_of_subset (fun n hn ↦ ?_) hS
  simp only [Set.mem_ofPred_eq] at hn ⊢
  rw [← dotProduct_laurentVec_rzStateVec P (le_max_right _ _) n, hn, dotProduct_zero]

/-- **Proposition `\ref{v0_appears_power}`**: over `ZMod (p ^ a)` (`p` prime, `a ≥ 1`), if
`P ^ p = expandVars p P` and `laurentDeg P - 1 ≤ m`, there exists `t₀ : ℕ` such that for every
`n : ℕ` with `p ∤ constantTerm (P ^ n)`, `rzStateVec P m 0` appears in
`(rzMorphism P p m).iterWord (rzStateVec P m n) t₀`. -/
theorem exists_v0_mem_iterate_rzMorphism_tildeLaurent {r p a m : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    {P : AddMonoidAlgebra (ZMod (p ^ a)) (Fin r → ℤ)}
    (hFrob : P ^ p = expandVars p P) (hP : laurentDeg P - 1 ≤ m) :
    ∃ t₀ : ℕ, ∀ n : ℕ,
      ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p) (constantTerm (P ^ n)) ≠ 0 →
        rzStateVec P m 0 ∈ (rzMorphism P p m).iterWord (rzStateVec P m n) t₀ := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  obtain ⟨t₀, ht₀⟩ := exists_v0_mem_iterate_rzMorphism_of_isUnit hp hFrob hP
  exact ⟨t₀, fun n hn ↦ ht₀ n (zmod_prime_pow_isUnit_of_cast_ne_zero hp ha hn)⟩

end PrimePowerEngines

/-! ### 3. Theorem `\ref{main_power}`: Prime-Power Linear Recurrence Dichotomy -/

section MainPower

private lemma constantTerm_mod_prime_pow_eq_blockSubst {r p a : ℕ} (hp : p.Prime) (_ha : 1 ≤ a)
    (P Q : AddMonoidAlgebra ℤ (Fin r → ℤ)) (n : ℕ) :
    let Φ := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (Int.castRingHom (ZMod (p ^ a)))
    let m := tildeLaurentDegBound p a (Φ P) (Φ Q)
    let ℓ := maxPrimeExp p ((Φ P) ^ (p ^ (a - 1)))
    ((constantTerm (P ^ n * Q) : ℤ) : ZMod (p ^ a)) =
      dotProduct
        (laurentVec m (laurentLambda (p ^ ℓ)
          ((Φ P) ^ ((⟨n % p ^ (a - 1), Nat.mod_lt n (pow_pos hp.pos _)⟩ :
            Fin (p ^ (a - 1))) : ℕ) * Φ Q)))
        (rzStateVec (tildeLaurentZMod p a P) m (n / p ^ (a - 1))) := by
  intro Φ m ℓ
  have hM : 0 < p ^ (a - 1) := pow_pos hp.pos _
  have hct : ((constantTerm (P ^ n * Q) : ℤ) : ZMod (p ^ a)) =
      constantTerm ((Φ P) ^ n * Φ Q) := by
    rw [← map_pow, ← map_mul, constantTerm_map_ringHom]
    rfl
  rw [hct]
  conv_lhs => rw [← Nat.div_add_mod n (p ^ (a - 1))]
  rw [constantTerm_pow_mul_add_prime_pow_sub_one hp (Φ P) (Φ Q) (n / p ^ (a - 1))
    (n % p ^ (a - 1))]
  have hdeg : laurentDeg (laurentLambda (p ^ ℓ) ((Φ P) ^ (n % p ^ (a - 1)) * Φ Q)) ≤ m :=
    le_tildeLaurentDegBound_slice p a (Φ P) (Φ Q) ⟨n % p ^ (a - 1), Nat.mod_lt n hM⟩
  exact (dotProduct_laurentVec_rzStateVec (tildeLaurent p a (Φ P)) hdeg (n / p ^ (a - 1))).symm

/-- **Theorem `\ref{main_power}` (linear recurrence direction)**: if `p` is prime, `1 ≤ a`, and
`¬ (p : ℤ) ∣ constantTerm (P ^ n)` for all `n : ℕ`, then
`n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod (p ^ a))` is linearly recurrent for every `Q` and
every `a ≥ 1`. -/
theorem isLinearlyRecurrentOneSided_constantTerm_mod_prime_pow_of_forall_not_dvd {r p a : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a) (P Q : AddMonoidAlgebra ℤ (Fin r → ℤ))
    (h : ∀ n : ℕ, ¬ (p : ℤ) ∣ constantTerm (P ^ n)) :
    InfiniteWord.IsLinearlyRecurrentOneSided
      fun n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod (p ^ a)) := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  let Φ := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (Int.castRingHom (ZMod (p ^ a)))
  let m := tildeLaurentDegBound p a (Φ P) (Φ Q)
  let ℓ := maxPrimeExp p ((Φ P) ^ (p ^ (a - 1)))
  have hFrob : tildeLaurentZMod p a P ^ p = expandVars p (tildeLaurentZMod p a P) :=
    tildeLaurent_pow_prime_eq_expandVars hp ha (Φ P)
  have hP : laurentDeg (tildeLaurentZMod p a P) - 1 ≤ m :=
    le_tildeLaurentDegBound_left p a (Φ P) (Φ Q)
  obtain ⟨t₀, ht₀⟩ := exists_v0_mem_iterate_rzMorphism_tildeLaurent hp ha hFrob hP
  have hndvd_tilde : ∀ q : ℕ,
      ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
        (constantTerm (tildeLaurentZMod p a P ^ q)) ≠ 0 := by
    intro q h0
    obtain ⟨n₀, hn₀⟩ := (exists_dvd_constantTerm_pow_iff_tildeLaurent hp ha P).mpr ⟨q, h0⟩
    exact h n₀ hn₀
  have hlr_vec : InfiniteWord.IsLinearlyRecurrentOneSided
      (rzStateVec (tildeLaurentZMod p a P) m) :=
    isLinearlyRecurrentOneSided_rzStateVec_of_forall_v0_mem hp.two_le hFrob hP
      fun q ↦ ht₀ q (hndvd_tilde q)
  have heq : (fun n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod (p ^ a))) =
      fun n ↦
        dotProduct
          (laurentVec m (laurentLambda (p ^ ℓ)
            ((Φ P) ^ ((⟨n % p ^ (a - 1), Nat.mod_lt n (pow_pos hp.pos _)⟩ :
              Fin (p ^ (a - 1))) : ℕ) * Φ Q)))
          (rzStateVec (tildeLaurentZMod p a P) m (n / p ^ (a - 1))) :=
    funext fun n ↦ constantTerm_mod_prime_pow_eq_blockSubst hp ha P Q n
  rw [heq]
  exact blockSubst_isLinearlyRecurrentOneSided (pow_pos hp.pos (a - 1)) hlr_vec
    fun v (k : Fin (p ^ (a - 1))) ↦
      dotProduct (laurentVec m (laurentLambda (p ^ ℓ) ((Φ P) ^ (k : ℕ) * Φ Q))) v

/-- **Theorem `\ref{main_power}` (density-`1` zero direction)**: if `p` is prime, `1 ≤ a`, and
`(p : ℤ) ∣ constantTerm (P ^ n₀)` for some `n₀ : ℕ`, then
`{n | ((constantTerm (P ^ n * Q) : ℤ) : ZMod (p ^ a)) = 0}` has asymptotic natural density `1`
for every `Q` and every `a ≥ 1`. -/
theorem hasAsymptoticDensity_one_constantTerm_mod_prime_pow {r p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (P Q : AddMonoidAlgebra ℤ (Fin r → ℤ))
    (h : ∃ n₀ : ℕ, (p : ℤ) ∣ constantTerm (P ^ n₀)) :
    HasAsymptoticDensity {n | ((constantTerm (P ^ n * Q) : ℤ) : ZMod (p ^ a)) = 0} 1 := by
  let Φ := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (Int.castRingHom (ZMod (p ^ a)))
  let m := tildeLaurentDegBound p a (Φ P) (Φ Q)
  have hFrob : tildeLaurentZMod p a P ^ p = expandVars p (tildeLaurentZMod p a P) :=
    tildeLaurent_pow_prime_eq_expandVars hp ha (Φ P)
  have hP : laurentDeg (tildeLaurentZMod p a P) - 1 ≤ m :=
    le_tildeLaurentDegBound_left p a (Φ P) (Φ Q)
  obtain ⟨n₀, hn₀⟩ := h
  have hn₀_tilde := dvd_constantTerm_tildeLaurent_pow_of_dvd hp ha P hn₀
  have hS : HasAsymptoticDensity {q | rzStateVec (tildeLaurentZMod p a P) m q = 0} 1 :=
    hasAsymptoticDensity_one_tildeLaurent_stateVec hp ha (tildeLaurentZMod p a P) hFrob hP hn₀_tilde
  have hdiv : HasAsymptoticDensity
      {n | n / p ^ (a - 1) ∈ {q | rzStateVec (tildeLaurentZMod p a P) m q = 0}} 1 :=
    hasAsymptoticDensity_one_div (pow_pos hp.pos (a - 1)) hS
  refine hasAsymptoticDensity_one_of_subset (fun n hn ↦ ?_) hdiv
  simp only [Set.mem_ofPred_eq] at hn ⊢
  rw [constantTerm_mod_prime_pow_eq_blockSubst hp ha P Q n, hn, dotProduct_zero]

/-- When `(p : ℤ) ∣ constantTerm (P ^ n₀)` for some `n₀` and
`((constantTerm (P ^ n * Q) : ℤ) : ZMod (p ^ a))` is not identically zero, the sequence is neither
uniformly recurrent nor linearly recurrent. -/
theorem not_isUniformlyRecurrentOneSided_constantTerm_mod_prime_pow {r p a : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) (P Q : AddMonoidAlgebra ℤ (Fin r → ℤ))
    (h0 : ∃ n₀ : ℕ, (p : ℤ) ∣ constantTerm (P ^ n₀))
    (hne : ∃ n₁ : ℕ, ((constantTerm (P ^ n₁ * Q) : ℤ) : ZMod (p ^ a)) ≠ 0) :
    ¬ InfiniteWord.IsUniformlyRecurrentOneSided
        fun n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod (p ^ a)) :=
  InfiniteWord.not_isUniformlyRecurrentOneSided_of_hasAsymptoticDensity_one
    (hasAsymptoticDensity_one_constantTerm_mod_prime_pow hp ha P Q h0) hne

/-- **Theorem `\ref{main_power}` (unconditional prime-power dichotomy)**: for any prime `p`,
exponent `a ≥ 1`, and integer Laurent polynomials `P` and `Q`, either
`n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod (p ^ a))` is linearly recurrent (in particular when
`p ∤ constantTerm (P ^ n)` for all `n < rzCheckBound r (laurentDeg P) p`) or `0` has asymptotic
density `1` (in particular when `p ∣ constantTerm (P ^ n₀)` for some
`n₀ < rzCheckBound r (laurentDeg P) p`). -/
theorem constantTerm_mod_prime_pow_dichotomy {r p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (P Q : AddMonoidAlgebra ℤ (Fin r → ℤ)) :
    (InfiniteWord.IsLinearlyRecurrentOneSided
        fun n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod (p ^ a))) ∨
      HasAsymptoticDensity {n | ((constantTerm (P ^ n * Q) : ℤ) : ZMod (p ^ a)) = 0} 1 := by
  by_cases h : ∀ n : ℕ, ¬ (p : ℤ) ∣ constantTerm (P ^ n)
  · exact Or.inl
      (isLinearlyRecurrentOneSided_constantTerm_mod_prime_pow_of_forall_not_dvd hp ha P Q h)
  · push Not at h
    exact Or.inr (hasAsymptoticDensity_one_constantTerm_mod_prime_pow hp ha P Q h)

/-- **Theorem `\ref{main_power}` (repaired biconditional)**: whenever
`n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod (p ^ a))` is not identically zero, it is linearly
recurrent if and only if `p ∤ constantTerm (P ^ n)` for all
`n < rzCheckBound r (laurentDeg P) p`. -/
theorem isLinearlyRecurrentOneSided_constantTerm_mod_prime_pow_iff {r p a : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) (P Q : AddMonoidAlgebra ℤ (Fin r → ℤ))
    (hne : ∃ n₁ : ℕ, ((constantTerm (P ^ n₁ * Q) : ℤ) : ZMod (p ^ a)) ≠ 0) :
    InfiniteWord.IsLinearlyRecurrentOneSided
        (fun n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod (p ^ a))) ↔
      ∀ n < rzCheckBound r (laurentDeg P) p, ¬ (p : ℤ) ∣ constantTerm (P ^ n) := by
  constructor
  · intro hlr n _ hdvd
    exact not_isUniformlyRecurrentOneSided_constantTerm_mod_prime_pow hp ha P Q ⟨n, hdvd⟩ hne
      hlr.isUniformlyRecurrentOneSided
  · intro hbound
    refine isLinearlyRecurrentOneSided_constantTerm_mod_prime_pow_of_forall_not_dvd hp ha P Q
      fun n hdvd ↦ ?_
    obtain ⟨n₀, hn₀_lt, hn₀_dvd⟩ := exists_lt_rzCheckBound_of_dvd_constantTerm hp ⟨n, hdvd⟩
    exact hbound n₀ hn₀_lt hn₀_dvd

end MainPower

/-! ### 4. Corollary `\ref{combinations_power}` and Prime-Power Recurrence -/

section CombinationsPowerAndRecurrence

/-- **Corollary `\ref{combinations_power}` (linear recurrence direction)**: for any prime `p`,
exponent `a ≥ 1`, finite shifts `k : Fin l → ℕ`, Laurent polynomials `Q : Fin l → ...`, and
deterministic map `F : (Fin l → ZMod (p ^ a)) → α`, if `¬ (p : ℤ) ∣ constantTerm (P ^ n)` for
all `n : ℕ`, then `b_n = F(ct[P^{n + k_1} Q_1] mod p^a, ..., ct[P^{n + k_l} Q_l] mod p^a)` is
linearly recurrent. -/
theorem isLinearlyRecurrentOneSided_window_constantTerm_mod_prime_pow_of_forall_not_dvd
    {α : Type*} {r p a l : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (k : Fin l → ℕ)
    (Q : Fin l → AddMonoidAlgebra ℤ (Fin r → ℤ))
    (F : (Fin l → ZMod (p ^ a)) → α)
    (h : ∀ n : ℕ, ¬ (p : ℤ) ∣ constantTerm (P ^ n)) :
    InfiniteWord.IsLinearlyRecurrentOneSided
      fun n ↦ F (fun i ↦ ((constantTerm (P ^ (n + k i) * Q i) : ℤ) : ZMod (p ^ a))) := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  let Φ := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (Int.castRingHom (ZMod (p ^ a)))
  let m : ℕ :=
    max (laurentDeg (tildeLaurent p a (Φ P)) - 1)
      (Finset.univ.sup fun i : Fin l ↦ tildeLaurentDegBound p a (Φ P) (Φ (Q i)))
  let ℓ := maxPrimeExp p ((Φ P) ^ (p ^ (a - 1)))
  have hFrob : tildeLaurentZMod p a P ^ p = expandVars p (tildeLaurentZMod p a P) :=
    tildeLaurent_pow_prime_eq_expandVars hp ha (Φ P)
  have hP : laurentDeg (tildeLaurentZMod p a P) - 1 ≤ m := le_max_left _ _
  obtain ⟨t₀, ht₀⟩ := exists_v0_mem_iterate_rzMorphism_tildeLaurent hp ha hFrob hP
  have hndvd_tilde : ∀ q : ℕ,
      ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
        (constantTerm (tildeLaurentZMod p a P ^ q)) ≠ 0 := by
    intro q h0
    obtain ⟨n₀, hn₀⟩ := (exists_dvd_constantTerm_pow_iff_tildeLaurent hp ha P).mpr ⟨q, h0⟩
    exact h n₀ hn₀
  have hlr_vec : InfiniteWord.IsLinearlyRecurrentOneSided
      (rzStateVec (tildeLaurentZMod p a P) m) :=
    isLinearlyRecurrentOneSided_rzStateVec_of_forall_v0_mem hp.two_le hFrob hP
      fun q ↦ ht₀ q (hndvd_tilde q)
  obtain ⟨seq, hseq_def, hseq_eq⟩ : ∃ seq : Fin l → ℕ → ZMod (p ^ a),
      (∀ i n, seq i n = dotProduct
        (laurentVec m (laurentLambda (p ^ ℓ)
          ((Φ P) ^ ((⟨n % p ^ (a - 1), Nat.mod_lt n (pow_pos hp.pos _)⟩ :
            Fin (p ^ (a - 1))) : ℕ) * Φ (Q i))))
        (rzStateVec (tildeLaurentZMod p a P) m (n / p ^ (a - 1)))) ∧
      (∀ i n, ((constantTerm (P ^ (n + k i) * Q i) : ℤ) : ZMod (p ^ a)) = seq i (n + k i)) := by
    refine ⟨fun i n ↦ dotProduct
      (laurentVec m (laurentLambda (p ^ ℓ)
        ((Φ P) ^ ((⟨n % p ^ (a - 1), Nat.mod_lt n (pow_pos hp.pos _)⟩ :
          Fin (p ^ (a - 1))) : ℕ) * Φ (Q i))))
      (rzStateVec (tildeLaurentZMod p a P) m (n / p ^ (a - 1))), fun _ _ ↦ rfl, fun i n ↦ ?_⟩
    have hM : 0 < p ^ (a - 1) := pow_pos hp.pos _
    have hct : ((constantTerm (P ^ (n + k i) * Q i) : ℤ) : ZMod (p ^ a)) =
        constantTerm ((Φ P) ^ (n + k i) * Φ (Q i)) := by
      rw [← map_pow, ← map_mul, constantTerm_map_ringHom]
      rfl
    rw [hct]
    conv_lhs => rw [← Nat.div_add_mod (n + k i) (p ^ (a - 1))]
    rw [constantTerm_pow_mul_add_prime_pow_sub_one hp (Φ P) (Φ (Q i))
      ((n + k i) / p ^ (a - 1)) ((n + k i) % p ^ (a - 1))]
    have hdeg1 := le_tildeLaurentDegBound_slice p a (Φ P) (Φ (Q i))
      ⟨(n + k i) % p ^ (a - 1), Nat.mod_lt (n + k i) hM⟩
    have hdeg2 : tildeLaurentDegBound p a (Φ P) (Φ (Q i)) ≤ m :=
      (Finset.le_sup (f := fun j : Fin l ↦ tildeLaurentDegBound p a (Φ P) (Φ (Q j)))
        (Finset.mem_univ i)).trans (le_max_right _ _)
    exact (dotProduct_laurentVec_rzStateVec (tildeLaurent p a (Φ P))
      (hdeg1.trans hdeg2) ((n + k i) / p ^ (a - 1))).symm
  have hlr_tuple : InfiniteWord.IsLinearlyRecurrentOneSided
      fun n ↦ fun i : Fin l ↦ seq i n := by
    have hbase := blockSubst_isLinearlyRecurrentOneSided (pow_pos hp.pos (a - 1)) hlr_vec
      fun v (d : Fin (p ^ (a - 1))) i ↦
        dotProduct (laurentVec m (laurentLambda (p ^ ℓ) ((Φ P) ^ (d : ℕ) * Φ (Q i)))) v
    have heq_tuple : (fun n ↦ fun i : Fin l ↦
        dotProduct
          (laurentVec m (laurentLambda (p ^ ℓ)
            ((Φ P) ^ ((⟨n % p ^ (a - 1), Nat.mod_lt n (pow_pos hp.pos _)⟩ :
              Fin (p ^ (a - 1))) : ℕ) * Φ (Q i))))
          (rzStateVec (tildeLaurentZMod p a P) m (n / p ^ (a - 1)))) =
        fun n ↦ fun i : Fin l ↦ seq i n := by
      funext n i
      exact (hseq_def i n).symm
    rwa [heq_tuple] at hbase
  have hwin := hlr_tuple.comp_window k fun w : Fin l → Fin l → ZMod (p ^ a) ↦ F fun i ↦ w i i
  have hfun : (fun n ↦ F (fun i ↦ ((constantTerm (P ^ (n + k i) * Q i) : ℤ) : ZMod (p ^ a)))) =
      fun n ↦ F (fun i ↦ seq i (n + k i)) := by
    funext n
    simp only [hseq_eq]
  rw [hfun]
  exact hwin

/-- **Corollary `\ref{combinations_power}` (density-`1` value direction)**: if `p` is prime,
`1 ≤ a`, and `(p : ℤ) ∣ constantTerm (P ^ n₀)` for some `n₀ : ℕ`, then `F(0, ..., 0)` occurs with
asymptotic natural density `1` in
`b_n = F(ct[P^{n + k_1} Q_1] mod p^a, ..., ct[P^{n + k_l} Q_l] mod p^a)`. -/
theorem hasAsymptoticDensity_one_window_constantTerm_mod_prime_pow
    {α : Type*} {r p a l : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (k : Fin l → ℕ)
    (Q : Fin l → AddMonoidAlgebra ℤ (Fin r → ℤ))
    (F : (Fin l → ZMod (p ^ a)) → α)
    (h : ∃ n₀ : ℕ, (p : ℤ) ∣ constantTerm (P ^ n₀)) :
    HasAsymptoticDensity
      {n | F (fun i ↦ ((constantTerm (P ^ (n + k i) * Q i) : ℤ) : ZMod (p ^ a))) = F 0} 1 := by
  have h_each : ∀ i : Fin l, HasAsymptoticDensity
      {n | ((constantTerm (P ^ (n + k i) * Q i) : ℤ) : ZMod (p ^ a)) = 0} 1 := fun i ↦
    hasAsymptoticDensity_one_shift
      (hasAsymptoticDensity_one_constantTerm_mod_prime_pow hp ha P (Q i) h) (k i)
  refine hasAsymptoticDensity_one_of_subset (fun n hn ↦ ?_)
    (hasAsymptoticDensity_one_iInter_fin h_each)
  simp only [Set.mem_ofPred_eq] at hn ⊢
  have hvec : (fun i : Fin l ↦ ((constantTerm (P ^ (n + k i) * Q i) : ℤ) : ZMod (p ^ a))) = 0 :=
    funext hn
  rw [hvec]

/-- **Corollary `\ref{combinations_power}` (repaired biconditional)**: whenever `b_n` does not
identically equal `F 0`, `b_n` is linearly recurrent if and only if
`p ∤ constantTerm (P ^ n)` for all `n < rzCheckBound r (laurentDeg P) p`. -/
theorem isLinearlyRecurrentOneSided_window_constantTerm_mod_prime_pow_iff
    {α : Type*} {r p a l : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (k : Fin l → ℕ)
    (Q : Fin l → AddMonoidAlgebra ℤ (Fin r → ℤ))
    (F : (Fin l → ZMod (p ^ a)) → α)
    (hne : ∃ n₁ : ℕ,
      F (fun i ↦ ((constantTerm (P ^ (n₁ + k i) * Q i) : ℤ) : ZMod (p ^ a))) ≠ F 0) :
    InfiniteWord.IsLinearlyRecurrentOneSided
        (fun n ↦ F (fun i ↦ ((constantTerm (P ^ (n + k i) * Q i) : ℤ) : ZMod (p ^ a)))) ↔
      ∀ n < rzCheckBound r (laurentDeg P) p, ¬ (p : ℤ) ∣ constantTerm (P ^ n) := by
  constructor
  · intro hlr n _ hdvd
    exact InfiniteWord.not_isUniformlyRecurrentOneSided_of_hasAsymptoticDensity_one
      (hasAsymptoticDensity_one_window_constantTerm_mod_prime_pow hp ha P k Q F ⟨n, hdvd⟩) hne
      hlr.isUniformlyRecurrentOneSided
  · intro hbound
    refine isLinearlyRecurrentOneSided_window_constantTerm_mod_prime_pow_of_forall_not_dvd hp ha P k
      Q F fun n hdvd ↦ ?_
    obtain ⟨n₀, hn₀_lt, hn₀_dvd⟩ := exists_lt_rzCheckBound_of_dvd_constantTerm hp ⟨n, hdvd⟩
    exact hbound n₀ hn₀_lt hn₀_dvd

/-- Linear-combination specialization of Corollary `\ref{combinations_power}`
(linear recurrence). -/
theorem isLinearlyRecurrentOneSided_linearCombination_constantTerm_mod_prime_pow_of_forall_not_dvd
    {r p a l : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (k : Fin l → ℕ)
    (Q : Fin l → AddMonoidAlgebra ℤ (Fin r → ℤ)) (β : Fin l → ZMod (p ^ a))
    (h : ∀ n : ℕ, ¬ (p : ℤ) ∣ constantTerm (P ^ n)) :
    InfiniteWord.IsLinearlyRecurrentOneSided
      fun n ↦ ∑ i : Fin l, β i * ((constantTerm (P ^ (n + k i) * Q i) : ℤ) : ZMod (p ^ a)) :=
  isLinearlyRecurrentOneSided_window_constantTerm_mod_prime_pow_of_forall_not_dvd hp ha P k Q
    (fun v ↦ ∑ i : Fin l, β i * v i) h

/-- Linear-combination specialization of Corollary `\ref{combinations_power}` (density-`1` zero). -/
theorem hasAsymptoticDensity_one_linearCombination_constantTerm_mod_prime_pow
    {r p a l : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (k : Fin l → ℕ)
    (Q : Fin l → AddMonoidAlgebra ℤ (Fin r → ℤ)) (β : Fin l → ZMod (p ^ a))
    (h : ∃ n₀ : ℕ, (p : ℤ) ∣ constantTerm (P ^ n₀)) :
    HasAsymptoticDensity
      {n | (∑ i : Fin l, β i * ((constantTerm (P ^ (n + k i) * Q i) : ℤ) : ZMod (p ^ a))) = 0}
      1 := by
  simpa using hasAsymptoticDensity_one_window_constantTerm_mod_prime_pow hp ha P k Q
    (fun v ↦ ∑ i : Fin l, β i * v i) h

/-- Linear-combination specialization of Corollary `\ref{combinations_power}` (biconditional). -/
theorem isLinearlyRecurrentOneSided_linearCombination_constantTerm_mod_prime_pow_iff
    {r p a l : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (k : Fin l → ℕ)
    (Q : Fin l → AddMonoidAlgebra ℤ (Fin r → ℤ)) (β : Fin l → ZMod (p ^ a))
    (hne : ∃ n₁ : ℕ,
      (∑ i : Fin l, β i * ((constantTerm (P ^ (n₁ + k i) * Q i) : ℤ) : ZMod (p ^ a))) ≠ 0) :
    InfiniteWord.IsLinearlyRecurrentOneSided
        (fun n ↦ ∑ i : Fin l, β i * ((constantTerm (P ^ (n + k i) * Q i) : ℤ) : ZMod (p ^ a))) ↔
      ∀ n < rzCheckBound r (laurentDeg P) p, ¬ (p : ℤ) ∣ constantTerm (P ^ n) := by
  simpa using isLinearlyRecurrentOneSided_window_constantTerm_mod_prime_pow_iff hp ha P k Q
    (fun v ↦ ∑ i : Fin l, β i * v i) (by simpa using hne)

/-- **Prime-power recurrence proposition (Section 5, line 379)**: if `p` is prime, `1 ≤ a`, and
there exists `n₀ > 0` with `¬ (p : ℤ) ∣ constantTerm (P ^ n₀)`, then
`n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod (p ^ a))` is recurrent. -/
theorem isRecurrentOneSided_constantTerm_mod_prime_pow {r p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (P Q : AddMonoidAlgebra ℤ (Fin r → ℤ))
    (h : ∃ n₀ : ℕ, 0 < n₀ ∧ ¬ (p : ℤ) ∣ constantTerm (P ^ n₀)) :
    InfiniteWord.IsRecurrentOneSided
      fun n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod (p ^ a)) := by
  let Φ := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (Int.castRingHom (ZMod (p ^ a)))
  let m := tildeLaurentDegBound p a (Φ P) (Φ Q)
  let ℓ := maxPrimeExp p ((Φ P) ^ (p ^ (a - 1)))
  have hFrob : tildeLaurentZMod p a P ^ p = expandVars p (tildeLaurentZMod p a P) :=
    tildeLaurent_pow_prime_eq_expandVars hp ha (Φ P)
  have hP : laurentDeg (tildeLaurentZMod p a P) - 1 ≤ m :=
    le_tildeLaurentDegBound_left p a (Φ P) (Φ Q)
  obtain ⟨n₀, hn₀_pos, hn₀_ndvd⟩ := h
  obtain ⟨t₀, ht₀⟩ := exists_v0_mem_iterate_rzMorphism_tildeLaurent hp ha hFrob hP
  have hndvd_p_pow : ¬ (p : ℤ) ∣ constantTerm (P ^ (p ^ (a - 1) * n₀)) := by
    let Φ₁ := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (Int.castRingHom (ZMod p))
    have hfrob_t : ∀ t : ℕ, (Φ₁ P) ^ (p ^ t) = expandVars (p ^ t) (Φ₁ P) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ, pow_mul, ih, ← map_pow, pow_prime_eq_expandVars_zmod hp (Φ₁ P),
          expandVars_expandVars]
    have hct_eq : constantTerm ((Φ₁ P) ^ (p ^ (a - 1) * n₀)) =
        constantTerm ((Φ₁ P) ^ n₀) := by
      rw [pow_mul, hfrob_t (a - 1), ← map_pow, constantTerm_def]
      have h0 : (0 : Fin r → ℤ) = fun _ ↦ ((p ^ (a - 1) : ℕ) : ℤ) * (0 : ℤ) := by ext _; simp
      conv_lhs => rw [h0, coeff_expandVars_mul (pow_pos hp.pos (a - 1))]
      rfl
    intro hdvd
    apply hn₀_ndvd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd ⊢
    change Int.castRingHom (ZMod p) (constantTerm (P ^ n₀)) = 0
    rw [← constantTerm_map_ringHom, map_pow]
    change constantTerm ((Φ₁ P) ^ n₀) = 0
    rw [← hct_eq, ← map_pow, constantTerm_map_ringHom]
    exact hdvd
  have hcast_ne : ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
      (constantTerm (tildeLaurentZMod p a P ^ n₀)) ≠ 0 := by
    intro h0
    rw [constantTerm_tildeLaurentZMod_pow hp] at h0
    have hcast : ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
        ((constantTerm (P ^ (p ^ (a - 1) * n₀)) : ℤ) : ZMod (p ^ a)) =
        ((constantTerm (P ^ (p ^ (a - 1) * n₀)) : ℤ) : ZMod p) := by simp
    rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    exact hndvd_p_pow h0
  have hrec_vec : InfiniteWord.IsRecurrentOneSided (rzStateVec (tildeLaurentZMod p a P) m) :=
    isRecurrentOneSided_rzStateVec_of_v0_mem_pos hp.two_le hn₀_pos hFrob hP (ht₀ n₀ hcast_ne)
  have heq : (fun n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod (p ^ a))) =
      fun n ↦
        dotProduct
          (laurentVec m (laurentLambda (p ^ ℓ)
            ((Φ P) ^ ((⟨n % p ^ (a - 1), Nat.mod_lt n (pow_pos hp.pos _)⟩ :
              Fin (p ^ (a - 1))) : ℕ) * Φ Q)))
          (rzStateVec (tildeLaurentZMod p a P) m (n / p ^ (a - 1))) :=
    funext fun n ↦ constantTerm_mod_prime_pow_eq_blockSubst hp ha P Q n
  rw [heq]
  exact blockSubst_isRecurrentOneSided (pow_pos hp.pos (a - 1)) hrec_vec
    fun v (k : Fin (p ^ (a - 1))) ↦
      dotProduct (laurentVec m (laurentLambda (p ^ ℓ) ((Φ P) ^ (k : ℕ) * Φ Q))) v

end CombinationsPowerAndRecurrence

end ConstantTermSeq

end Papers.arxiv_2503_21988
