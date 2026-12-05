module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin Ho Lee, Emanuele Viola, "Pseudorandom
   bits for non-commutative programs", arXiv:2506.01832, https://arxiv.org/abs/2506.01832.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01832.Defs
public import Papers.arxiv_2506_01832.RepTheory
public import Papers.arxiv_2506_01832.MixingGroupsCore
public import Papers.arxiv_2506_01832.PGroupsHash
public import Mathlib.Data.ZMod.Basic
import Cslib.Probability.StatisticalDistance
import CslibFrontier.Crypto.Primitives.PRG.Nisan.Bits
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Commutative-group PRGs for `(ℓ, 1, q)`-block products (`claim:gkm-prg`, Section 7.2)

This module formalizes Section 7.2 of Lee–Viola (arXiv:2506.01832):
- `counterexample_literal_gkm_prg`: compiling witness showing that the literal statement of
  `claim:gkm-prg` (which omits a `+ log log n` term in the seed length) fails for `n > 2 ^ (2 ^ s)`.
- `gkm_parseval_reduction_int`: faithful formalization of the character-to-integer-linear-form
  reduction in the proof of `claim:gkm-prg` (`commGroup_irrep_scalar` + `L1`-bounded linear form).
- `gkm_prg_of_linear_form_prg`: conditional bridge turning any PRG for bounded-`L1` integer linear
  forms (`lem:gkm-prg`, Gopalan–Kane–Meka [GKM18]) into a PRG for `(ℓ, 1, q)`-block products over
  any finite commutative group `G`.
- `claim_gkm_prg`: 100% unconditional PRG for `(ℓ, 1, q)`-block products over any finite commutative
  group `G`, constructed via `hashReduceVars` composed with Nisan's bit-string PRG
  `Cslib.Crypto.PRG.Nisan.bitGenerator` from `CslibFrontier`.
-/

public section

namespace Papers.arxiv_2506_01832

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Crypto.PRG.Nisan Cslib.Probability Finset
open scoped BigOperators Cslib.Probability.PMF Matrix.Norms.L2Operator

/-! ### Counterexample to omitting `+ log log n` in `claim:gkm-prg` -/

/-- Compiling witness showing that no PRG `P : BitString s → BitString n` with seed length `s`
independent of `n` can `ε`-fool all `(2, 1, 0)`-block products over `Multiplicative (ZMod 2)` when
`ε < 1 / 2` and `2 ^ (2 ^ s) < n`. By pigeonhole on the `n` output coordinate columns
`BitString s → Bool`, two distinct coordinates `i ≠ j` must coincide on every seed `u`, so the
2-variable parity block product `x_i + x_j (mod 2)` is identically `0` on `P(U_s)` while uniform on
`U_n` (total variation distance `1 / 2`). -/
theorem counterexample_literal_gkm_prg (s n : ℕ) (hn : 2 ^ (2 ^ s) < n) {ε : ℝ} (hε : ε < 1 / 2)
    (P : BitString s → BitString n) :
    ¬ ∀ (B : BlockProduct n 2 1 0 (Multiplicative (ZMod 2))),
        FoolsFn (genDist P) ε B.eval := by
  classical
  intro hfools
  have hcard : Fintype.card (BitString s → Bool) < Fintype.card (Fin n) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact hn
  obtain ⟨i, j, hij, hcol⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin n => fun u : BitString s => P u k) hcard
  have hPeq : ∀ u : BitString s, P u i = P u j := fun u => congrFun hcol u
  let B : BlockProduct n 2 1 0 (Multiplicative (ZMod 2)) :=
    { spill := ∅
      card_spill := by simp
      blocks := fun t => if t.1 = 0 then {i} else {j}
      card_blocks := fun t => by split_ifs <;> simp
      pairwise_disjoint := fun t₁ t₂ ht => by
        fin_cases t₁ <;> fin_cases t₂
        · exact absurd rfl ht
        · simp [hij]
        · simp [hij.symm]
        · exact absurd rfl ht
      disjoint_spill := fun _ => Finset.disjoint_empty_left _
      spillPrefix := fun _ => 1
      spillAfter := fun _ _ => 1
      blockFn := fun t a =>
        if ht : t.1 = 0 then
          if a ⟨i, by simp [ht]⟩ then Multiplicative.ofAdd (1 : ZMod 2) else 1
        else
          if a ⟨j, by simp [ht]⟩ then Multiplicative.ofAdd (1 : ZMod 2) else 1 }
  have hBeval : ∀ x : BitString n,
      B.eval x =
        (if x i then Multiplicative.ofAdd (1 : ZMod 2) else 1) *
        (if x j then Multiplicative.ofAdd (1 : ZMod 2) else 1) := by
    intro x
    simp only [BlockProduct.eval_eq_prod, B, List.finRange_succ, List.finRange_zero, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, one_mul, mul_one, Fin.val_zero, Fin.val_succ,
      ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Finset.restrict]
    rfl
  have hPconst : ∀ u : BitString s, B.eval (P u) = 1 := by
    intro u
    rw [hBeval, hPeq u]
    cases P u j
    · simp
    · simp only [↓reduceIte, ← ofAdd_add]
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h2, ofAdd_zero]
  have hP1 : (((genDist P).map B.eval) 1).toReal = 1 := by
    have hmap : (genDist P).map B.eval = PMF.pure 1 := by
      rw [genDist_eq_map, PMF.map_comp]
      have hcomp : B.eval ∘ P = Function.const (BitString s) (1 : Multiplicative (ZMod 2)) :=
        funext hPconst
      rw [hcomp, PMF.map_const]
    rw [hmap, PMF.pure_apply_self, ENNReal.toReal_one]
  have hU1 : (((uniformBits n).map B.eval) 1).toReal = 1 / 2 := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
    simp only [uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply, Fintype.card_fun,
      Fintype.card_bool,
      Fintype.card_fin, apply_ite ENNReal.toReal, ENNReal.toReal_zero]
    trans ∑ _x ∈ Finset.univ.filter (fun x : BitString n => (1 : Multiplicative (ZMod 2)) =
      B.eval x),
        ((2 ^ n : ENNReal)⁻¹).toReal
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => by
        by_cases h : (1 : Multiplicative (ZMod 2)) = B.eval x <;> simp [h]
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat]
    have hiff : ∀ x : BitString n, (1 : Multiplicative (ZMod 2)) = B.eval x ↔ x i = x j := by
      intro x
      rw [hBeval]
      cases x i <;> cases x j <;> decide
    have hfilt : (Finset.univ.filter fun x : BitString n =>
        (1 : Multiplicative (ZMod 2)) = B.eval x) =
        Finset.univ.filter fun x : BitString n => x i = x j := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
    rw [hfilt]
    let eFlip : {x : BitString n // x i = x j} × Bool ≃ BitString n :=
      { toFun := fun ⟨⟨x, _⟩, b⟩ k => if k = j then xor (x j) b else x k
        invFun := fun y =>
          ⟨⟨fun k => if k = j then y i else y k, by simp [hij]⟩, xor (y i) (y j)⟩
        left_inv := fun ⟨⟨x, hx⟩, b⟩ => by
          apply Prod.ext
          · apply Subtype.ext; funext k
            by_cases hk : k = j
            · subst hk; simp [hij, hx]
            · simp [hk]
          · simp only [hij, ↓reduceIte]
            rw [hx]
            cases x j <;> cases b <;> rfl
        right_inv := fun y => by
          funext k
          by_cases hk : k = j
          · subst hk
            simp only [↓reduceIte]
            cases y i <;> cases y k <;> rfl
          · simp [hk] }
    have hcnt : (Finset.univ.filter fun x : BitString n => x i = x j).card * 2 = 2 ^ n := by
      have hc := Fintype.card_congr eFlip
      simpa [Fintype.card_prod, Fintype.card_subtype] using hc
    have hcnt_r : ((Finset.univ.filter fun x : BitString n => x i = x j).card : ℝ) * 2 =
        (2 : ℝ) ^ n := by exact_mod_cast hcnt
    have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
    calc ((Finset.univ.filter fun x : BitString n => x i = x j).card : ℝ) * ((2 : ℝ) ^ n)⁻¹
        = (((Finset.univ.filter fun x : BitString n => x i = x j).card : ℝ) * 2) *
            ((2 : ℝ) ^ n)⁻¹ / 2 := by ring
      _ = (2 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹ / 2 := by rw [hcnt_r]
      _ = 1 / 2 := by field_simp
  have hdist_ge : (1 / 2 : ℝ) ≤ dist ((genDist P).map B.eval) ((uniformBits n).map B.eval) := by
    rw [Cslib.Probability.PMF.dist_eq]
    have hsum1 : ∑ g : Multiplicative (ZMod 2), (((genDist P).map B.eval) g).toReal = 1 :=
      Cslib.Probability.PMF.sum_toReal _
    have hsum2 : ∑ g : Multiplicative (ZMod 2), (((uniformBits n).map B.eval) g).toReal = 1 :=
      Cslib.Probability.PMF.sum_toReal _
    have hpair : (Finset.univ : Finset (Multiplicative (ZMod 2))) =
        {1, Multiplicative.ofAdd (1 : ZMod 2)} := by
      ext g
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have h : Multiplicative.toAdd g = 0 ∨ Multiplicative.toAdd g = 1 := by
        generalize Multiplicative.toAdd g = a
        fin_cases a
        · left; rfl
        · right; rfl
      rcases h with h | h
      · left; exact Multiplicative.toAdd.injective (by simpa using h)
      · right; exact Multiplicative.toAdd.injective (by simpa using h)
    have hne1 : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd (1 : ZMod 2) := by decide
    rw [hpair, Finset.sum_pair hne1] at hsum1 hsum2 ⊢
    rw [hP1] at hsum1 ⊢
    rw [hU1] at hsum2 ⊢
    have hP0 : (((genDist P).map B.eval) (Multiplicative.ofAdd (1 : ZMod 2))).toReal = 0 := by
      linarith
    have hU0 : (((uniformBits n).map B.eval) (Multiplicative.ofAdd (1 : ZMod 2))).toReal =
      1 / 2 := by
      linarith
    rw [hP0, hU0]
    norm_num
  have hle : dist ((genDist P).map B.eval) ((uniformBits n).map B.eval) ≤ ε := hfools B
  linarith

/-! ### Character-to-integer-linear-form reduction (`claim:gkm-prg` / `lem:gkm-prg`) -/

/-- Every `m`-th root of unity in `ℂ` is a power `exp(2πi k / m)` for some `k ∈ Fin m`. -/
private lemma exists_rootOfUnity_pow_exp {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : z ^ m = 1) :
    ∃ k : Fin m, z = Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) / (m : ℂ)) := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hnorm : ‖z‖ = 1 := by
    have h1 : ‖z‖ ^ m = 1 := by rw [← norm_pow, hz, norm_one]
    have hnn : 0 ≤ ‖z‖ := norm_nonneg z
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖z‖ ^ m < 1 := by
        calc ‖z‖ ^ m < 1 ^ m := pow_lt_pow_left₀ hlt hnn hm.ne'
          _ = 1 := one_pow m
      linarith
    · have : 1 < ‖z‖ ^ m := by
        calc (1 : ℝ) = 1 ^ m := (one_pow m).symm
          _ < ‖z‖ ^ m := pow_lt_pow_left₀ hgt zero_le_one hm.ne'
      linarith
  have hz_exp : Complex.exp (Complex.arg z * Complex.I) = z := by
    simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I z
  have hexp_eq : Complex.exp ((m : ℂ) * (Complex.arg z * Complex.I)) = 1 := by
    rw [Complex.exp_nat_mul, hz_exp, hz]
  rw [Complex.exp_eq_one_iff] at hexp_eq
  obtain ⟨r, hr⟩ := hexp_eq
  have harg_eq : (m : ℂ) * Complex.arg z = r * (2 * Real.pi) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have : (m : ℂ) * Complex.arg z * Complex.I = (r * (2 * Real.pi)) * Complex.I := by
      calc (m : ℂ) * Complex.arg z * Complex.I = (m : ℂ) * (Complex.arg z * Complex.I) := by ring
        _ = r * (2 * Real.pi * Complex.I) := hr
        _ = (r * (2 * Real.pi)) * Complex.I := by ring
    exact mul_right_cancel₀ hI this
  let k_int : ℤ := r % (m : ℤ)
  have hk_nn : 0 ≤ k_int := Int.emod_nonneg r (Int.natCast_ne_zero.mpr hm.ne')
  have hk_lt : k_int < (m : ℤ) := Int.emod_lt_of_pos r (Int.natCast_pos.mpr hm)
  let k : Fin m := ⟨k_int.toNat, by omega⟩
  refine ⟨k, ?_⟩
  rw [← hz_exp]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨r / (m : ℤ), ?_⟩
  have hdiv : (r : ℂ) = (r / (m : ℤ) : ℤ) * (m : ℂ) + (k.1 : ℂ) := by
    have hZ : r = (m : ℤ) * (r / (m : ℤ)) + r % (m : ℤ) := (Int.mul_ediv_add_emod r m).symm
    have hk_eq : ((k.1 : ℕ) : ℤ) = r % (m : ℤ) := Int.toNat_of_nonneg hk_nn
    have hZ' : r = (r / (m : ℤ)) * (m : ℤ) + ((k.1 : ℕ) : ℤ) := by linarith
    exact_mod_cast hZ'
  have hstep : (Complex.arg z : ℂ) = (r : ℂ) * (2 * Real.pi) / (m : ℂ) := by
    rw [eq_div_iff hm_ne, mul_comm]; exact harg_eq
  rw [hstep, hdiv]
  field_simp [hm_ne]
  ring

/-- **Integer linear form reduction** (proof of `claim:gkm-prg`, Section 7.2):
For any finite commutative group `G` of order `m`, any irreducible representation `c` of `G`, and
any `(ℓ, 1, q)`-block product `B` on `n` bits over `G`, there exists an integer weight vector
`w : Fin n → ℤ` with `L1` norm `∑ j, |(w j : ℝ)| ≤ m * ℓ + 2 ^ (Nat.clog 2 (m * ℓ + 1)) * 2 ^ q`
and a unit-modulus decoder `ψ : ℤ → ℂ` (`‖ψ z‖ = 1`) such that
`irrepMatrix c.model (B.eval x) = ψ (∑ j, w j * (if x j then 1 else 0)) • 1` for every `x`. -/
theorem gkm_parseval_reduction_int {G : Type*} [CommGroup G] [Fintype G]
    {n ℓ q : ℕ} (B : BlockProduct n ℓ 1 q G) :
    let _ : TopologicalSpace G := ⊥
    ∀ c : TauCeti.IrrepClass ℂ G,
      ∃ (w : Fin n → ℤ) (ψ : ℤ → ℂ),
        (∀ z : ℤ, ‖ψ z‖ = 1) ∧
        (∑ j : Fin n, |(w j : ℝ)|) ≤
          (Fintype.card G : ℝ) * (ℓ : ℝ) +
            (2 : ℝ) ^ (Nat.clog 2 (Fintype.card G * ℓ + 1)) * (2 : ℝ) ^ q ∧
        ∀ x : BitString n,
          irrepMatrix c.model (B.eval x) =
            ψ (∑ j : Fin n, w j * (if x j then 1 else 0)) •
              (1 : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ) := by
  classical
  intro _ c
  let m : ℕ := Fintype.card G
  have hm_pos : 0 < m := Fintype.card_pos
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  obtain ⟨χ, hχ_mat, hχ_norm⟩ := commGroup_irrep_scalar c
  -- `χ` is a multiplicative character into `m`-th roots of unity.
  have hχ_mul : ∀ g₁ g₂ : G, χ (g₁ * g₂) = χ g₁ * χ g₂ := χ.map_mul
  have hχ_one : χ 1 = 1 := by
    have h1 := hχ_mat 1
    rw [map_one] at h1
    have h00 := congrFun (congrFun h1 ⟨0, c.model.dim_pos⟩) ⟨0, c.model.dim_pos⟩
    simp only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] at h00
    exact h00.symm
  have hχ_pow : ∀ g : G, (χ g) ^ m = 1 := by
    intro g
    have hpow : ∀ k : ℕ, χ (g ^ k) = (χ g) ^ k := fun k => by
      induction k with
      | zero => simp [hχ_one]
      | succ k ih => rw [pow_succ, hχ_mul, ih, pow_succ]
    rw [← hpow, pow_card_eq_one, hχ_one]
  let ω (a : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (m : ℂ))
  have hω_add : ∀ a b : ℤ, ω (a + b) = ω a * ω b := fun a b => by
    dsimp [ω]; rw [Int.cast_add, ← Complex.exp_add]; congr 1; ring
  have hω_norm : ∀ a : ℤ, ‖ω a‖ = 1 := fun a => by
    dsimp [ω]
    have hrew : (2 * Real.pi * Complex.I * (a : ℂ) / (m : ℂ)) =
        ((2 * Real.pi * (a : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  let logOf (g : G) : Fin m := (exists_rootOfUnity_pow_exp hm_pos (hχ_pow g)).choose
  have hlogOf : ∀ g : G, χ g = ω (logOf g).1 := fun g => by
    simpa [ω] using (exists_rootOfUnity_pow_exp hm_pos (hχ_pow g)).choose_spec
  -- Decompose each block `i : Fin ℓ`: either empty (constant) or singleton `{j_i}`.
  have hblk_card : ∀ i : Fin ℓ, (B.blocks i).card ≤ 1 := B.card_blocks
  let hasIdx (i : Fin ℓ) : Prop := (B.blocks i).Nonempty
  let blkElem (i : Fin ℓ) (hi : hasIdx i) : Fin n := hi.choose
  have hblk_eq : ∀ i (hi : hasIdx i), B.blocks i = {blkElem i hi} := fun i hi => by
    have hle := hblk_card i
    have hpos : 0 < (B.blocks i).card := hi.card_pos
    have hcard1 : (B.blocks i).card = 1 := by omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
    have hmem : blkElem i hi ∈ B.blocks i := hi.choose_spec
    rw [ha, Finset.mem_singleton] at hmem
    rw [ha, hmem]
  -- For each block `i`, compute base log `b_i` (when bit = false) and slope `a_i ∈ [0, m)`!
  let valBit (i : Fin ℓ) (hi : hasIdx i) (bit : Bool) : G :=
    B.blockFn i (fun _ => bit)
  let baseLog (i : Fin ℓ) : ℤ :=
    if hi : hasIdx i then (logOf (valBit i hi false)).1
    else (logOf (B.blockFn i (fun x =>
      False.elim (Finset.notMem_empty x.1 (Finset.not_nonempty_iff_eq_empty.mp hi ▸ x.2))))).1
  let slopeLog (i : Fin ℓ) : ℤ :=
    if hi : hasIdx i then
      (((logOf (valBit i hi true)).1 : ℤ) - ((logOf (valBit i hi false)).1 : ℤ)) % (m : ℤ)
    else 0
  have hslope_nn : ∀ i, 0 ≤ slopeLog i := fun i => by
    dsimp [slopeLog]; split_ifs
    · exact Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hm_pos.ne')
    · exact le_rfl
  have hslope_lt : ∀ i, slopeLog i < m := fun i => by
    dsimp [slopeLog]; split_ifs
    · exact Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hm_pos)
    · exact_mod_cast hm_pos
  have hω_mod : ∀ a : ℤ, ω (a % (m : ℤ)) = ω a := fun a => by
    dsimp [ω]
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-(a / (m : ℤ)), ?_⟩
    have hZ : a = (m : ℤ) * (a / (m : ℤ)) + a % (m : ℤ) := (Int.mul_ediv_add_emod a m).symm
    have hZ_sub : a % (m : ℤ) = a - (m : ℤ) * (a / (m : ℤ)) := by linarith
    have hC : ((a % (m : ℤ) : ℤ) : ℂ) = (a : ℂ) - (m : ℂ) * ((a / (m : ℤ) : ℤ) : ℂ) := by
      exact_mod_cast hZ_sub
    rw [hC]; push_cast; field_simp [hm_ne]; ring
  have hblk_eval : ∀ i (x : BitString n),
      χ (B.blockFn i ((B.blocks i).restrict x)) =
        ω (baseLog i) * ω (if hi : hasIdx i then slopeLog i * (if x (blkElem i hi) then 1 else 0)
          else 0) := by
    intro i x
    by_cases hi : hasIdx i
    · have hfn_eq : (B.blocks i).restrict x = fun _ => x (blkElem i hi) := by
        funext ⟨k, hk⟩
        have hk_eq : k = blkElem i hi := by
          rw [hblk_eq i hi, Finset.mem_singleton] at hk; exact hk
        simp [Finset.restrict, hk_eq]
      rw [hfn_eq]
      cases hx : x (blkElem i hi)
      · simp only [hi, ↓reduceDIte, hx, Bool.false_eq_true, ↓reduceIte, mul_zero, baseLog, valBit]
        rw [hlogOf]; dsimp [ω]; simp
      · simp only [hi, ↓reduceDIte, hx, ↓reduceIte, mul_one, baseLog, slopeLog]
        rw [hω_mod, ← hω_add]
        have hsum_eq :
            (((logOf (valBit i hi false)).1 : ℤ) +
              (((logOf (valBit i hi true)).1 : ℤ) - ((logOf (valBit i hi false)).1 : ℤ))) =
            ((logOf (valBit i hi true)).1 : ℤ) := by ring
        rw [hsum_eq, ← hlogOf]
    · have hemp : B.blocks i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hi
      have hfn_eq : (B.blocks i).restrict x =
          (fun x : B.blocks i =>
            False.elim (Finset.notMem_empty x.1 (hemp ▸ x.2))) := by
        funext ⟨k, hk⟩; exact False.elim (Finset.notMem_empty k (hemp ▸ hk))
      rw [hfn_eq]
      simp only [hi, ↓reduceDIte, baseLog]
      rw [hlogOf]; dsimp [ω]; simp
  -- Index `B.spill` by `Fin B.spill.card` and pack its bits above `2 ^ B_shift`!
  let sCard : ℕ := B.spill.card
  have hsCard_le : sCard ≤ q := B.card_spill
  let eSpill : Fin sCard ≃ B.spill := (Fintype.equivFinOfCardEq (Fintype.card_coe B.spill)).symm
  let B_shift : ℕ := Nat.clog 2 (m * ℓ + 1)
  have hshift_gt : m * ℓ < 2 ^ B_shift := by
    have h1 : m * ℓ + 1 ≤ 2 ^ B_shift := Nat.le_pow_clog (by decide : 1 < 2) (m * ℓ + 1)
    omega
  -- Define integer weight `w : Fin n → ℤ`.
  let w : Fin n → ℤ := fun j =>
    if hj : j ∈ B.spill then
      ((2 ^ B_shift : ℕ) : ℤ) * ((2 ^ (eSpill.symm ⟨j, hj⟩).1 : ℕ) : ℤ)
    else
      ∑ i : Fin ℓ, if hi : hasIdx i then if j = blkElem i hi then slopeLog i else 0 else 0
  have hblk_not_spill : ∀ i (hi : hasIdx i), blkElem i hi ∉ B.spill := fun i hi =>
    Finset.disjoint_right.mp (B.disjoint_spill i) hi.choose_spec
  have hblk_inj : ∀ i₁ i₂ (hi₁ : hasIdx i₁) (hi₂ : hasIdx i₂),
      blkElem i₁ hi₁ = blkElem i₂ hi₂ → i₁ = i₂ := by
    intro i₁ i₂ hi₁ hi₂ heq
    by_contra hne
    have hdisj := B.pairwise_disjoint hne
    have hm1 : blkElem i₁ hi₁ ∈ B.blocks i₁ := hi₁.choose_spec
    have hm2 : blkElem i₂ hi₂ ∈ B.blocks i₂ := hi₂.choose_spec
    rw [← heq] at hm2
    exact Finset.disjoint_left.mp hdisj hm1 hm2
  -- Express `∑ j, w j * (if x j then 1 else 0)` as `S_blk x + 2 ^ B_shift * S_spill x`!
  let S_blk (x : BitString n) : ℤ :=
    ∑ i : Fin ℓ, if hi : hasIdx i then slopeLog i * (if x (blkElem i hi) then 1 else 0) else 0
  let S_spill (x : BitString n) : ℤ :=
    ∑ r : Fin sCard, ((2 ^ r.1 : ℕ) : ℤ) * (if x (eSpill r).1 then 1 else 0)
  have hF_eq : ∀ x : BitString n,
      (∑ j : Fin n, w j * (if x j then 1 else 0)) =
        S_blk x + ((2 ^ B_shift : ℕ) : ℤ) * S_spill x := by
    intro x
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j ∈ B.spill)]
    rw [add_comm]
    congr 1
    · -- Non-spill part equals `S_blk x`!
      have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ B.spill),
          w j * (if x j then 1 else 0)) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ B.spill),
            ∑ i : Fin ℓ,
              if hi : hasIdx i then
                if j = blkElem i hi then slopeLog i * (if x j then 1 else 0) else 0
              else 0 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hnot : j ∉ B.spill := (Finset.mem_filter.mp hj).2
        simp only [w, hnot, ↓reduceDIte, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : hasIdx i
      · simp only [hi, ↓reduceDIte]
        rw [Finset.sum_eq_single (blkElem i hi)]
        · simp
        · intro j _ hne; simp [hne]
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (blkElem i hi),
            hblk_not_spill i hi⟩) hnot
      · simp [hi]
    · -- Spill part equals `2 ^ B_shift * S_spill x`!
      dsimp [S_spill]
      rw [Finset.mul_sum]
      have hfilt : Finset.univ.filter (fun j : Fin n => j ∈ B.spill) = B.spill := by
        ext j; simp
      rw [hfilt, ← Finset.sum_attach B.spill]
      refine Fintype.sum_equiv eSpill.symm _ _ fun ⟨j, hj⟩ => ?_
      simp only [w, hj, ↓reduceDIte, Equiv.apply_symm_apply, Nat.cast_pow, Nat.cast_ofNat]
      ring
  have hSblk_nn : ∀ x, 0 ≤ S_blk x := fun x =>
    Finset.sum_nonneg fun i _ => by
      by_cases hi : hasIdx i
      · simp only [hi, ↓reduceDIte]
        exact mul_nonneg (hslope_nn i) (by split_ifs <;> norm_num)
      · simp [hi]
  have hSblk_lt : ∀ x, S_blk x < ((2 ^ B_shift : ℕ) : ℤ) := fun x => by
    have hle : S_blk x ≤ (ℓ : ℤ) * (m : ℤ) := by
      calc S_blk x ≤ ∑ _i : Fin ℓ, (m : ℤ) := Finset.sum_le_sum fun i _ => by
            by_cases hi : hasIdx i
            · simp only [hi, ↓reduceDIte]
              have := hslope_lt i; have := hslope_nn i; split_ifs <;> omega
            · simp only [hi, ↓reduceDIte]; exact_mod_cast hm_pos.le
        _ = (ℓ : ℤ) * (m : ℤ) := by simp
    have hlt' : (m : ℤ) * (ℓ : ℤ) < ((2 ^ B_shift : ℕ) : ℤ) := by exact_mod_cast hshift_gt
    linarith
  have hSspill_nn : ∀ x, 0 ≤ S_spill x := fun x =>
    Finset.sum_nonneg fun r _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)
  let decodeSpill (u : ℤ) : B.spill → Bool := fun j =>
    Nat.testBit u.toNat (eSpill.symm j).1
  have hdecode_spill : ∀ x : BitString n, decodeSpill (S_spill x) = B.spill.restrict x := by
    intro x
    funext j
    have hval : (S_spill x).toNat = ∑ r : Fin sCard, if x (eSpill r).1 then 2 ^ r.1 else 0 := by
      have hcast : ((∑ r : Fin sCard, if x (eSpill r).1 then 2 ^ r.1 else 0 : ℕ) : ℤ) =
          S_spill x := by
        dsimp [S_spill]; push_cast
        refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
      omega
    dsimp [decodeSpill, Finset.restrict]
    rw [hval]
    have htest : ∀ (N : ℕ) (f : Fin N → Bool) (k : Fin N),
        Nat.testBit (∑ r : Fin N, if f r then 2 ^ r.1 else 0) k.1 = f k := by
      intro N
      induction N with
      | zero => intro _ k; exact Fin.elim0 k
      | succ N ih =>
        intro f k
        rw [Fin.sum_univ_succ]
        have hsum_even : (∑ r : Fin N, if f r.succ then 2 ^ (r.1 + 1) else 0) =
            2 * ∑ r : Fin N, if f r.succ then 2 ^ r.1 else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp [pow_succ, mul_comm]
        simp only [Fin.val_succ, hsum_even]
        cases k using Fin.cases with
        | zero =>
          simp only [Fin.val_zero, pow_zero, Nat.testBit_zero]
          cases f 0 <;> simp
        | succ k' =>
          simp only [Fin.val_succ, Fin.val_zero, pow_zero, Nat.testBit_succ]
          have hdiv : ((if f 0 then 1 else 0) +
              2 * ∑ r : Fin N, if f r.succ then 2 ^ r.1 else 0) / 2 =
              ∑ r : Fin N, if f r.succ then 2 ^ r.1 else 0 := by
            cases f 0 <;> simp [Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
          rw [hdiv]
          exact ih (fun r => f r.succ) k'
    simpa [Equiv.apply_symm_apply] using htest sCard (fun r => x (eSpill r).1) (eSpill.symm j)
  let spillProd (a : B.spill → Bool) : G :=
    B.spillPrefix a * ((List.finRange ℓ).map fun i => B.spillAfter i a).prod
  let totalBase : ℤ := ∑ i : Fin ℓ, baseLog i
  let ψ : ℤ → ℂ := fun z =>
    let rem : ℤ := z % ((2 ^ B_shift : ℕ) : ℤ)
    let quo : ℤ := z / ((2 ^ B_shift : ℕ) : ℤ)
    χ (spillProd (decodeSpill quo)) * ω (totalBase + rem)
  refine ⟨w, ψ, ?_, ?_, ?_⟩
  · intro z
    dsimp only [ψ]
    rw [norm_mul, hχ_norm.1 _, hω_norm, mul_one]
  · -- L1 bound on `w`!
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j ∈ B.spill)]
    rw [add_comm]
    refine add_le_add ?_ ?_
    · have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ B.spill), |(w j : ℝ)| ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ B.spill),
            ∑ i : Fin ℓ,
              if hi : hasIdx i then if j = blkElem i hi then (slopeLog i : ℝ) else 0 else 0 := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hnot : j ∉ B.spill := (Finset.mem_filter.mp hj).2
        simp only [w, hnot, ↓reduceDIte, Int.cast_sum]
        have hnn : 0 ≤ ∑ i : Fin ℓ,
            ((if hi : hasIdx i then if j = blkElem i hi then slopeLog i else 0 else 0 : ℤ) : ℝ) :=
          Finset.sum_nonneg fun i _ => by
            by_cases hi : hasIdx i
            · simp only [hi, ↓reduceDIte]
              by_cases hj' : j = blkElem i hi <;> simp [hj', hslope_nn i]
            · simp [hi]
        rw [abs_of_nonneg hnn]
        refine Finset.sum_le_sum fun i _ => by
          by_cases hi : hasIdx i
          · simp only [hi, ↓reduceDIte]; by_cases hj' : j = blkElem i hi <;> simp [hj']
          · simp [hi]
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ B.spill), |(w j : ℝ)|
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ B.spill),
              ∑ i : Fin ℓ,
                if hi : hasIdx i then if j = blkElem i hi then (slopeLog i : ℝ) else 0 else 0 := h1
        _ = ∑ i : Fin ℓ, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ∉ B.spill),
              if hi : hasIdx i then if j = blkElem i hi then (slopeLog i : ℝ) else 0 else 0 :=
            Finset.sum_comm
        _ ≤ ∑ _i : Fin ℓ, (m : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hi : hasIdx i
            · simp only [hi, ↓reduceDIte]
              rw [Finset.sum_eq_single (blkElem i hi)]
              · simp only [↓reduceIte]; exact_mod_cast (hslope_lt i).le
              · intro j _ hne; simp [hne]
              · intro hnot
                exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (blkElem i hi),
                  hblk_not_spill i hi⟩) hnot
            · simp only [hi, ↓reduceDIte, Finset.sum_const_zero]; positivity
        _ = (m : ℝ) * (ℓ : ℝ) := by simp [mul_comm]
    · have hfilt : Finset.univ.filter (fun j : Fin n => j ∈ B.spill) = B.spill := by
        ext j; simp
      rw [hfilt, ← Finset.sum_attach B.spill]
      have hrew : ∑ j ∈ B.spill.attach, |(w j.1 : ℝ)| =
          (2 : ℝ) ^ B_shift * ∑ r : Fin sCard, (2 : ℝ) ^ r.1 := by
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv eSpill.symm _ _ fun ⟨j, hj⟩ => ?_
        simp only [w, hj, ↓reduceDIte, Int.cast_mul, Nat.cast_pow]
        rw [abs_of_nonneg (by positivity)]
        push_cast; rfl
      rw [hrew]
      have hgeom : ∑ r : Fin sCard, (2 : ℝ) ^ r.1 ≤ (2 : ℝ) ^ q := by
        have hsum_nat : ∑ r : Fin sCard, 2 ^ r.1 + 1 = 2 ^ sCard := by
          clear hrew hfilt hblk_inj hblk_not_spill hblk_eval hω_mod hslope_lt hslope_nn
          induction sCard with
          | zero => simp
          | succ k ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc,
            Fin.val_last]; omega
        have h1 : (∑ r : Fin sCard, (2 : ℝ) ^ r.1) ≤ (2 : ℝ) ^ sCard := by
          have : ∑ r : Fin sCard, 2 ^ r.1 ≤ 2 ^ sCard := by omega
          exact_mod_cast this
        exact h1.trans (pow_le_pow_right₀ (by norm_num) hsCard_le)
      gcongr
  · -- Evaluation identity!
    intro x
    rw [hχ_mat]
    congr 1
    rw [hF_eq x]
    have h2pos : (0 : ℤ) < ((2 ^ B_shift : ℕ) : ℤ) := by positivity
    have hrem : (S_blk x + ((2 ^ B_shift : ℕ) : ℤ) * S_spill x) % ((2 ^ B_shift : ℕ) : ℤ) =
        S_blk x := by
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (hSblk_nn x) (hSblk_lt x)]
    have hquo : (S_blk x + ((2 ^ B_shift : ℕ) : ℤ) * S_spill x) / ((2 ^ B_shift : ℕ) : ℤ) =
        S_spill x := by
      rw [Int.add_mul_ediv_left _ _ h2pos.ne', Int.ediv_eq_zero_of_lt (hSblk_nn x) (hSblk_lt x),
        zero_add]
    dsimp only [ψ]
    rw [hrem, hquo, hdecode_spill x]
    -- Expand `χ (B.eval x)` using commutativity of `G`!
    simp only [BlockProduct.eval_eq_prod]
    rw [hχ_mul]
    have hlist_split :
        ((List.finRange ℓ).map fun i =>
          B.blockFn i ((B.blocks i).restrict x) * B.spillAfter i (B.spill.restrict x)).prod =
        ((List.finRange ℓ).map fun i => B.blockFn i ((B.blocks i).restrict x)).prod *
        ((List.finRange ℓ).map fun i => B.spillAfter i (B.spill.restrict x)).prod := by
      have hcomm : ∀ (l : List (Fin ℓ)) (f g : Fin ℓ → G),
          (l.map fun i => f i * g i).prod = (l.map f).prod * (l.map g).prod := by
        intro l f g
        induction l with
        | nil => simp
        | cons a t ih => simp only [List.map_cons, List.prod_cons, ih]; ac_rfl
      exact hcomm _ _ _
    rw [hlist_split, hχ_mul, ← mul_assoc, mul_comm (χ (B.spillPrefix _)), mul_assoc, ← hχ_mul]
    dsimp [spillProd]
    rw [mul_comm (χ (B.spillPrefix _ * _))]
    congr 1
    -- Finally prove `χ (∏ i, B.blockFn i _) = ω (totalBase + S_blk x)`!
    have hχ_list : ∀ (l : List G), χ l.prod = (l.map χ).prod := fun l => by
      induction l with
      | nil => exact hχ_one
      | cons a t ih => rw [List.prod_cons, List.map_cons, List.prod_cons, hχ_mul, ih]
    rw [hχ_list, List.map_map]
    have hfinset :
        ((List.finRange ℓ).map (χ ∘ fun i => B.blockFn i ((B.blocks i).restrict x))).prod =
        ∏ i : Fin ℓ, χ (B.blockFn i ((B.blocks i).restrict x)) := by
      rw [← List.prod_toFinset _ (List.nodup_finRange ℓ), List.toFinset_finRange]; rfl
    rw [hfinset]
    have hω_sum : ∀ (f : Fin ℓ → ℤ), ∏ i : Fin ℓ, ω (f i) = ω (∑ i : Fin ℓ, f i) := fun f => by
      have hgen : ∀ (s : Finset (Fin ℓ)), ∏ i ∈ s, ω (f i) = ω (∑ i ∈ s, f i) := fun s => by
        induction s using Finset.cons_induction with
        | empty => simp [ω]
        | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, hω_add]
      exact hgen Finset.univ
    rw [hω_add, ← hω_sum, ← hω_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hblk_eval i x

/-- **Conditional GKM bridge** (`claim:gkm-prg` assuming `lem:gkm-prg`):
Any PRG `P : BitString s → BitString n` that `δ`-fools every integer linear form
`∑ j, w j * (if x j then 1 else 0)` of `L1` weight at most
`m * ℓ + 2 ^ (Nat.clog 2 (m * ℓ + 1)) * 2 ^ q` fools every `(ℓ, 1, q)`-block product over any
finite commutative group `G` of order `m` with total variation error `2 * √m * δ`. -/
theorem gkm_prg_of_linear_form_prg {G : Type*} [CommGroup G] [Fintype G]
    {n ℓ q s : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (P : BitString s → BitString n)
    (hP_lin : ∀ w : Fin n → ℤ,
      (∑ j : Fin n, |(w j : ℝ)|) ≤
        (Fintype.card G : ℝ) * (ℓ : ℝ) +
          (2 : ℝ) ^ (Nat.clog 2 (Fintype.card G * ℓ + 1)) * (2 : ℝ) ^ q →
      let L : BitString n → ℤ := fun x => ∑ j : Fin n, w j * (if x j then 1 else 0)
      (∑ z ∈ Finset.univ.image L,
        |(((genDist P).map L) z).toReal - (((uniformBits n).map L) z).toReal|) / 2 ≤ δ) :
    ∀ B : BlockProduct n ℓ 1 q G,
      FoolsFn (genDist P) (2 * Real.sqrt (Fintype.card G : ℝ) * δ) B.eval := by
  classical
  let _ : TopologicalSpace G := ⊥
  intro B
  simp only [foolsFn_iff]
  refine (claim_closeness ((genDist P).map B.eval) ((uniformBits n).map B.eval)
      (ε := 2 * δ) (by positivity) ?_).trans ?_
  · intro c
    obtain ⟨w, ψ, hψ_norm, hw_l1, hB_eq⟩ := gkm_parseval_reduction_int B c
    let linForm (x : BitString n) : ℤ := ∑ j : Fin n, w j * (if x j then 1 else 0)
    have hmap_exp : ∀ D : PMF (BitString n),
        ∑ g : G, ((D.map B.eval) g).toReal • irrepMatrix c.model g =
        (∑ z ∈ Finset.univ.image linForm, (((D.map linForm) z).toReal : ℂ) * ψ z) •
          (1 : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ) := by
      intro D
      have h1 : ∑ g : G, ((D.map B.eval) g).toReal • irrepMatrix c.model g =
          ∑ x : BitString n, (D x).toReal • irrepMatrix c.model (B.eval x) := by
        simp only [PMF.map_apply, tsum_fintype]
        trans ∑ g : G, ∑ x : BitString n, (D x).toReal •
            if g = B.eval x then irrepMatrix c.model g else 0
        · refine Finset.sum_congr rfl fun g _ => ?_
          rw [ENNReal.toReal_sum (fun _ _ => by
            split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]), Finset.sum_smul]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (B.eval x)]
        · simp
        · intro g _ hg; simp [hg]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1]
      have h2 : ∑ x : BitString n, (D x).toReal • irrepMatrix c.model (B.eval x) =
          (∑ x : BitString n, ((D x).toReal : ℂ) * ψ (linForm x)) •
            (1 : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ) := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun x _ => by rw [hB_eq x, ← smul_assoc, Complex.real_smul]
      rw [h2]
      congr 1
      trans ∑ z ∈ Finset.univ.image linForm,
          ∑ x : BitString n, if z = linForm x then ((D x).toReal : ℂ) * ψ z else 0
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (linForm x)]
        · simp
        · intro z _ hz; simp [hz]
        · intro h; exact absurd (Finset.mem_image_of_mem linForm (Finset.mem_univ x)) h
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ => by
            split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [hmap_exp (genDist P), hmap_exp (uniformBits n), ← sub_smul]
    have hsmul_norm : ∀ (α : ℂ),
        ‖α • (1 : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ)‖ ≤ ‖α‖ := by
      intro α
      rw [norm_smul]
      calc ‖α‖ * ‖(1 : Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ)‖ ≤ ‖α‖ * 1 :=
            mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (norm_nonneg _)
        _ = ‖α‖ := mul_one _
    refine (hsmul_norm _).trans ?_
    rw [← Finset.sum_sub_distrib]
    have hbound : ‖∑ z ∈ Finset.univ.image linForm,
        ((((genDist P).map linForm z).toReal : ℂ) * ψ z -
          (((uniformBits n).map linForm z).toReal : ℂ) * ψ z)‖ ≤
        ∑ z ∈ Finset.univ.image linForm,
          |(((genDist P).map linForm) z).toReal - (((uniformBits n).map linForm) z).toReal| := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      rw [← sub_mul, norm_mul, hψ_norm, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
    have htv := hP_lin w hw_l1
    dsimp only at htv
    exact hbound.trans (by linarith)
  · have hnn : 0 ≤ Real.sqrt (Fintype.card G : ℝ) * δ := by positivity
    linarith

/-! ### Unconditional PRG for `(ℓ, 1, q)`-block products over commutative groups via Nisan PRG -/

/-- For a read-once branching program `P : ReadOnceProgram L S Bool`, the acceptance probability on
`uniformBits L` equals the `Cslib.Probability.dens` of the accepting set. -/
private lemma map_uniformBits_eq_dens {L : ℕ} {S : Type*} (P : ReadOnceProgram L S Bool) :
    (((uniformBits L).map P.eval) true).toReal =
      (dens {y : BitString L | P.eval y = true} : ℝ) := by
  classical
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ => by
      split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
  simp only [uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply, apply_ite ENNReal.toReal,
    ENNReal.toReal_zero]
  trans ∑ _y ∈ Finset.univ.filter (fun y : BitString L => true = P.eval y),
      ((Fintype.card (BitString L) : ENNReal)⁻¹).toReal
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => by by_cases h : true = P.eval y <;> simp [h]
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, dens,
    div_eq_mul_inv]
  have hset : (Finset.univ.filter fun y : BitString L => true = P.eval y) =
      Finset.univ.filter fun y : BitString L => P.eval y = true := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact eq_comm
  rw [hset]; push_cast; rfl

/-- For Nisan's bit-string generator `bitGenerator n0 k` reindexed via
`eSeed : BitString sN ≃ BitSeed n0 k`, the acceptance probability of `P` equals
`dens {z : BitSeed n0 k | P.eval (bitGenerator n0 k z) = true}`. -/
private lemma map_bitGenerator_eq_dens {n0 k sN : ℕ} {S : Type*}
    (eSeed : BitString sN ≃ BitSeed n0 k) (P : ReadOnceProgram (2 ^ k * n0) S Bool) :
    (((genDist (fun u => bitGenerator n0 k (eSeed u))).map P.eval) true).toReal =
      (dens {z : BitSeed n0 k | P.eval (bitGenerator n0 k z) = true} : ℝ) := by
  classical
  rw [genDist_eq_map, PMF.map_comp, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ => by
      split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
  simp only [uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply, Function.comp_apply,
    apply_ite ENNReal.toReal, ENNReal.toReal_zero]
  have hcard : Fintype.card (BitString sN) = Fintype.card (BitSeed n0 k) :=
    Fintype.card_congr eSeed
  rw [hcard, Fintype.sum_equiv eSeed _ (fun z =>
    if true = P.eval (bitGenerator n0 k z) then ((Fintype.card (BitSeed n0 k) : ENNReal)⁻¹).toReal
    else 0) (fun _ => rfl)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, dens, div_eq_mul_inv]
  have hset : (Finset.univ.filter fun z : BitSeed n0 k => true = P.eval (bitGenerator n0 k z)) =
      Finset.univ.filter fun z : BitSeed n0 k => P.eval (bitGenerator n0 k z) = true := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact eq_comm
  rw [hset]; push_cast; rfl

/-- A `(ℓ, 1, q)`-block product `B` on `N` bits over a finite commutative group `G` can be tested
for `B.eval (y ∘ castLE) = g₀` by a `ReadOnceProgram L (G × BitString q) Bool` for any `L ≥ N`. -/
private lemma exists_robp_of_comm_blockProduct {G : Type*} [CommGroup G] [Finite G] [DecidableEq G]
    {N L ℓ q : ℕ} (hNL : N ≤ L) (B : BlockProduct N ℓ 1 q G) (g₀ : G) :
    ∃ P : ReadOnceProgram L (G × BitString q) Bool,
      ∀ y : BitString L,
        P.eval y = decide (B.eval (fun j : Fin N => y (Fin.castLE hNL j)) = g₀) := by
  classical
  have _ : Fintype G := Fintype.ofFinite G
  let hasIdx (i : Fin ℓ) : Prop := (B.blocks i).Nonempty
  let blkElem (i : Fin ℓ) (hi : hasIdx i) : Fin N := hi.choose
  have hblk_eq : ∀ i (hi : hasIdx i), B.blocks i = {blkElem i hi} := fun i hi => by
    have hcard1 : (B.blocks i).card = 1 := by
      have := B.card_blocks i; have := hi.card_pos; omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
    have hmem : blkElem i hi ∈ B.blocks i := hi.choose_spec
    rw [ha, Finset.mem_singleton] at hmem
    rw [ha, hmem]
  let sCard : ℕ := B.spill.card
  have hsCard_le : sCard ≤ q := B.card_spill
  let eSpill : Fin sCard ≃ B.spill := (Fintype.equivFinOfCardEq (Fintype.card_coe B.spill)).symm
  let emptyProd : G :=
    ∏ i : Fin ℓ,
      if hi : hasIdx i then 1
      else B.blockFn i (fun x =>
        False.elim (Finset.notMem_empty x.1 (Finset.not_nonempty_iff_eq_empty.mp hi ▸ x.2)))
  let spillFn (sp : BitString q) : B.spill → Bool := fun j =>
    sp ⟨(eSpill.symm j).1, lt_of_lt_of_le (eSpill.symm j).2 hsCard_le⟩
  let spillProd (a : B.spill → Bool) : G :=
    B.spillPrefix a * ((List.finRange ℓ).map fun i => B.spillAfter i a).prod
  let stepFn (r : Fin L) (st : G × BitString q) (bit : Bool) : G × BitString q :=
    if hr : r.1 < N then
      let j : Fin N := ⟨r.1, hr⟩
      let mult : G := ∏ i : Fin ℓ,
        if hi : hasIdx i then if j = blkElem i hi then B.blockFn i (fun _ => bit) else 1
        else 1
      let sp' : BitString q := fun t =>
        if ht : t.1 < sCard then
          if j = (eSpill ⟨t.1, ht⟩).1 then bit else st.2 t
        else st.2 t
      (st.1 * mult, sp')
    else st
  let P : ReadOnceProgram L (G × BitString q) Bool :=
    { start := (1, fun _ => false)
      step := stepFn
      accept := fun st => decide (st.1 * emptyProd * spillProd (spillFn st.2) = g₀) }
  refine ⟨P, fun y => ?_⟩
  let yN : BitString N := fun j => y (Fin.castLE hNL j)
  have hfold : ∀ k (hk : k ≤ L),
      Fin.foldl k (fun st i => P.step ⟨i.1, lt_of_lt_of_le i.2 hk⟩ st (y ⟨i.1,
        lt_of_lt_of_le i.2 hk⟩))
        P.start =
      (∏ i : Fin ℓ,
        if hi : hasIdx i then
          if (blkElem i hi).1 < k then B.blockFn i (fun _ => yN (blkElem i hi)) else 1
        else 1,
       fun t : Fin q =>
        if ht : t.1 < sCard then
          if (eSpill ⟨t.1, ht⟩).1.1 < k then yN (eSpill ⟨t.1, ht⟩).1 else false
        else false) := by
    intro k
    induction k with
    | zero => intro _; simp [P, Fin.foldl_zero]
    | succ k ih =>
      intro hk
      rw [Fin.foldl_succ_last]
      have hk' : k ≤ L := Nat.le_of_succ_le hk
      have hsub_eq :
          Fin.foldl k (fun x1 (x2 : Fin k) => P.step ⟨x2.castSucc.1,
            lt_of_lt_of_le x2.castSucc.2 hk⟩
            x1 (y ⟨x2.castSucc.1, lt_of_lt_of_le x2.castSucc.2 hk⟩)) P.start =
          Fin.foldl k (fun st (i : Fin k) => P.step ⟨i.1, lt_of_lt_of_le i.2 hk'⟩ st
            (y ⟨i.1, lt_of_lt_of_le i.2 hk'⟩)) P.start := rfl
      rw [hsub_eq, ih hk']
      apply Prod.ext
      · dsimp only [P, stepFn]
        simp only [Fin.val_last]
        by_cases hkn : k < N
        · simp only [hkn, ↓reduceDIte, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hi : hasIdx i
          · simp only [hi, ↓reduceDIte]
            by_cases hlt : (blkElem i hi).1 < k
            · have hne : (⟨k, hkn⟩ : Fin N) ≠ blkElem i hi := fun he => by
                have := congrArg Fin.val he; dsimp only at this; omega
              have hlt' : (blkElem i hi).1 < k + 1 := by omega
              simp [hlt, hne, hlt']
            · by_cases heq : (blkElem i hi).1 = k
              · have hfin : (⟨k, hkn⟩ : Fin N) = blkElem i hi := Fin.ext heq.symm
                have hlt' : (blkElem i hi).1 < k + 1 := by omega
                simp only [hlt, hfin, hlt', ↓reduceIte, one_mul]
                congr 1; funext _; dsimp [yN, Fin.castLE]; congr 1; exact Fin.ext heq.symm
              · have hne : (⟨k, hkn⟩ : Fin N) ≠ blkElem i hi := fun he =>
                  heq (congrArg Fin.val he).symm
                have hlt' : ¬ ((blkElem i hi).1 < k + 1) := by omega
                simp [hlt, hne, hlt']
          · simp [hi]
        · simp only [hkn, ↓reduceDIte]
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hi : hasIdx i
          · have hlt : (blkElem i hi).1 < k := lt_of_lt_of_le (blkElem i hi).2 (not_lt.mp hkn)
            have hlt' : (blkElem i hi).1 < k + 1 := by omega
            simp [hi, hlt, hlt']
          · simp [hi]
      · funext t
        dsimp only [P, stepFn]
        simp only [Fin.val_last]
        by_cases hkn : k < N
        · simp only [hkn, ↓reduceDIte]
          by_cases ht : t.1 < sCard
          · simp only [ht, ↓reduceDIte]
            by_cases heq : (eSpill ⟨t.1, ht⟩).1.1 = k
            · have hfin : (⟨k, hkn⟩ : Fin N) = (eSpill ⟨t.1, ht⟩).1 := Fin.ext heq.symm
              have hlt' : (eSpill ⟨t.1, ht⟩).1.1 < k + 1 := by omega
              simp only [hfin, hlt', ↓reduceIte]
              dsimp [yN, Fin.castLE]; congr 1; exact Fin.ext heq.symm
            · have hne : (⟨k, hkn⟩ : Fin N) ≠ (eSpill ⟨t.1, ht⟩).1 := fun he =>
                heq (congrArg Fin.val he).symm
              have hiff : (eSpill ⟨t.1, ht⟩).1.1 < k ↔ (eSpill ⟨t.1, ht⟩).1.1 < k + 1 := by omega
              simp [hne, hiff]
          · simp [ht]
        · simp only [hkn, ↓reduceDIte]
          by_cases ht : t.1 < sCard
          · have hlt : (eSpill ⟨t.1, ht⟩).1.1 < k :=
              lt_of_lt_of_le (eSpill ⟨t.1, ht⟩).1.2 (not_lt.mp hkn)
            have hlt' : (eSpill ⟨t.1, ht⟩).1.1 < k + 1 := by omega
            simp [ht, hlt, hlt']
          · simp [ht]
  have hfinal := hfold L le_rfl
  dsimp only [ReadOnceProgram.eval, ReadOnceProgram.finalState]
  have hfold_eq : Fin.foldl L (fun s i => P.step i s (y i)) P.start =
      Fin.foldl L (fun st i => P.step ⟨i.1, lt_of_lt_of_le i.2 le_rfl⟩ st
        (y ⟨i.1, lt_of_lt_of_le i.2 le_rfl⟩)) P.start := rfl
  rw [hfold_eq, hfinal]
  dsimp only [P]
  congr 1
  have hsp_eq : spillFn (fun t : Fin q =>
      if ht : t.1 < sCard then
        if (eSpill ⟨t.1, ht⟩).1.1 < L then yN (eSpill ⟨t.1, ht⟩).1 else false
      else false) = B.spill.restrict yN := by
    funext j
    have hlt : (eSpill.symm j).1 < sCard := (eSpill.symm j).2
    have hltL : (eSpill ⟨(eSpill.symm j).1, hlt⟩).1.1 < L :=
      lt_of_lt_of_le (eSpill ⟨(eSpill.symm j).1, hlt⟩).1.2 hNL
    simp only [spillFn, hlt, ↓reduceDIte, hltL, ↓reduceIte, Finset.restrict]
    have heq : eSpill ⟨(eSpill.symm j).1, hlt⟩ = j := by
      have : (⟨(eSpill.symm j).1, hlt⟩ : Fin sCard) = eSpill.symm j := Fin.ext rfl
      rw [this, Equiv.apply_symm_apply]
    rw [heq]
  rw [hsp_eq]
  have hblk_prod :
      (∏ i : Fin ℓ,
        if hi : hasIdx i then
          if (blkElem i hi).1 < L then B.blockFn i (fun _ => yN (blkElem i hi)) else 1
        else 1) * emptyProd =
      ∏ i : Fin ℓ, B.blockFn i ((B.blocks i).restrict yN) := by
    dsimp only [emptyProd]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : hasIdx i
    · have hlt : (blkElem i hi).1 < L := lt_of_lt_of_le (blkElem i hi).2 hNL
      simp only [hi, ↓reduceDIte, hlt, ↓reduceIte, mul_one]
      congr 1; funext ⟨k, hk⟩
      have hk_eq : k = blkElem i hi := by rw [hblk_eq i hi, Finset.mem_singleton] at hk; exact hk
      simp [Finset.restrict, hk_eq]
    · have hemp : B.blocks i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hi
      simp only [hi, ↓reduceDIte, one_mul]
      congr 1; funext ⟨k, hk⟩
      exact False.elim (Finset.notMem_empty k (hemp ▸ hk))
  rw [hblk_prod]
  simp only [BlockProduct.eval_eq_prod]
  dsimp only [spillProd]
  have hlist_split :
      ((List.finRange ℓ).map fun i =>
        B.blockFn i ((B.blocks i).restrict yN) * B.spillAfter i (B.spill.restrict yN)).prod =
      ((List.finRange ℓ).map fun i => B.blockFn i ((B.blocks i).restrict yN)).prod *
      ((List.finRange ℓ).map fun i => B.spillAfter i (B.spill.restrict yN)).prod := by
    have hcomm : ∀ (l : List (Fin ℓ)) (f g : Fin ℓ → G),
        (l.map fun i => f i * g i).prod = (l.map f).prod * (l.map g).prod := by
      intro l f g
      induction l with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.prod_cons, ih]; ac_rfl
    exact hcomm _ _ _
  have hlist_finset :
      ((List.finRange ℓ).map fun i => B.blockFn i ((B.blocks i).restrict yN)).prod =
      ∏ i : Fin ℓ, B.blockFn i ((B.blocks i).restrict yN) := by
    rw [← List.prod_toFinset _ (List.nodup_finRange ℓ)]
    simp [List.toFinset_finRange]
  rw [hlist_split, hlist_finset]
  ac_rfl

private lemma uniformBits_map_comp_inj {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (f : α → Fin N) (hf : Function.Injective f) :
    (uniformBits N).map (fun x : BitString N => fun a : α => x (f a)) =
      PMF.uniformOfFintype (α → Bool) := by
  classical
  let img := Finset.univ.image f
  have hcard_img : img.card = Fintype.card α := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
  ext v
  simp only [uniformBits_eq_uniformOfFintype, PMF.map_apply, PMF.uniformOfFintype_apply,
    tsum_fintype]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun x : BitString N => v = fun a => x (f a)).card =
      2 ^ (N - img.card) := by
    have hbij : (Finset.univ.filter fun x : BitString N => v = fun a => x (f a)).card =
        Fintype.card ({j : Fin N // j ∉ img} → Bool) := by
      refine Finset.card_bij (fun x _ j => x j.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro x₁ hx₁ x₂ hx₂ heq
        funext j
        by_cases hj : j ∈ img
        · rcases Finset.mem_image.mp hj with ⟨a, _, rfl⟩
          have h1 := congrFun (Finset.mem_filter.mp hx₁).2 a
          have h2 := congrFun (Finset.mem_filter.mp hx₂).2 a
          rw [← h1, ← h2]
        · exact congrFun heq ⟨j, hj⟩
      · intro b _
        refine ⟨fun j =>
          if hj : j ∈ img then v (Finset.mem_image.mp hj).choose else b ⟨j, hj⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          funext a
          have hj : f a ∈ img := Finset.mem_image_of_mem f (Finset.mem_univ a)
          simp only [hj, ↓reduceDIte]
          generalize_proofs hpf
          exact congrArg v (hf hpf.choose_spec).symm
        · funext ⟨j, hj⟩; simp [hj]
    rw [hbij]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe]
  rw [hcard, hcard_img]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hle : Fintype.card α ≤ N := by rw [← hcard_img]; simpa using Finset.card_le_univ img
  have hpow : (2 : ENNReal) ^ N =
    (2 : ENNReal) ^ (N - Fintype.card α) * (2 : ENNReal) ^ Fintype.card α := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hcast1 : ((2 ^ (N - Fintype.card α) : ℕ) : ENNReal) =
    (2 : ENNReal) ^ (N - Fintype.card α) := by
    push_cast; rfl
  have hcast2 : ((2 ^ N : ℕ) : ENNReal) = (2 : ENNReal) ^ N := by push_cast; rfl
  have hcast3 : ((2 ^ Fintype.card α : ℕ) : ENNReal) = (2 : ENNReal) ^ Fintype.card α := by
    push_cast; rfl
  rw [hcast1, hcast2, hcast3, hpow, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)),
    ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]

/-- **Unconditional PRG for `(ℓ, 1, q)`-block products over finite commutative groups**
(unconditional realization of `claim:gkm-prg`, Section 7.2):
For every finite commutative group `G`, there exists a constant `c_G : ℕ` (depending only on `G`)
such that for all `n ℓ q : ℕ` and `ε > 0`, there is an explicit PRG `P : BitString s → BitString n`
with seed length
`s ≤ c_G * (Nat.clog 2 (ℓ + q + 2) + q + Nat.ceil (Real.log (1 / min ε 1)) + 1) *`
`  (Nat.clog 2 (ℓ + q + 2) + Nat.ceil (Real.log (1 / min ε 1)) + 1) +`
`  4 * Nat.clog 2 (Nat.clog 2 (n + 2) + 2)`
that `ε`-fools every `(ℓ, 1, q)`-block product on `n` bits over `G`.

Constructed unconditionally by composing `hashReduceVars` (reducing `n` variables to
`N = O((ℓ + q)^2 / ε)`) with Nisan's bit-string PRG `Cslib.Crypto.PRG.Nisan.bitGenerator`. -/
theorem claim_gkm_prg {G : Type*} [CommGroup G] [Fintype G] :
    ∃ c_G : ℕ, ∀ (n ℓ q : ℕ) {ε : ℝ}, 0 < ε →
      ∃ (s : ℕ) (P : BitString s → BitString n),
        s ≤ c_G * (Nat.clog 2 (ℓ + q + 2) + q + Nat.ceil (Real.log (1 / min ε 1)) + 1) *
            (Nat.clog 2 (ℓ + q + 2) + Nat.ceil (Real.log (1 / min ε 1)) + 1) +
            4 * Nat.clog 2 (Nat.clog 2 (n + 2) + 2) ∧
        ∀ B : BlockProduct n ℓ 1 q G, FoolsFn (genDist P) ε B.eval := by
  classical
  let m : ℕ := Fintype.card G
  have hm_pos : 0 < m := Fintype.card_pos
  let logM : ℕ := Nat.clog 2 (m + 2) + 1
  refine ⟨2 ^ 10 * (logM + 10), fun n ℓ q ε hε => ?_⟩
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  let ε2 : ℝ := ε' / 2
  have hε2_pos : 0 < ε2 := half_pos hε'_pos
  let L_M : ℕ := Nat.clog 2 (ℓ + q + 2)
  let L_ε : ℕ := Nat.ceil (Real.log (1 / ε'))
  -- Step 1: Hash `n` variables down to `N = 2 ^ b` variables with error `ε2 = ε' / 2`.
  let M : ℕ := ℓ + q
  let b : ℕ := Nat.clog 2 (Nat.ceil ((2 : ℝ) * ((M : ℝ) + 1) ^ 2 / min ε2 1) + 2)
  obtain ⟨sH, H, hsH_le, hH_inj⟩ := hashReduceVars n M hε2_pos
  let N : ℕ := 2 ^ b
  -- Step 2: Apply Nisan's PRG `bitGenerator n0 b` on `2 ^ b * n0 ≥ N` bits!
  let n0 : ℕ := 2 * (b + q + 2 * logM + 2 * L_ε + 6)
  have hn0_pos : 1 ≤ n0 := by omega
  have hNL : N ≤ 2 ^ b * n0 := Nat.le_mul_of_pos_right N hn0_pos
  let sN : ℕ := n0 + b * (3 * n0 - 1)
  let eSeed : BitString sN ≃ BitSeed n0 b :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (BitString sN) = 2 ^ sN)).trans
      (Fintype.equivFinOfCardEq (by
        rw [card_bitSeed] : Fintype.card (BitSeed n0 b) = 2 ^ sN)).symm
  let genNisan : BitString sN → BitString N := fun uN j =>
    bitGenerator n0 b (eSeed uN) (Fin.castLE hNL j)
  -- Combined generator `P : BitString (sH + sN) → BitString n`.
  let s : ℕ := sH + sN
  let P : BitString s → BitString n := fun u =>
    let uH : BitString sH := fun j => u ⟨j.1, by omega⟩
    let uN : BitString sN := fun j => u ⟨sH + j.1, by omega⟩
    genNisan uN ∘ H uH
  have hinv_ε_le : 1 / ε' ≤ (2 : ℝ) ^ (2 * L_ε) := by
    have hge1 : 1 ≤ 1 / ε' := (one_le_div hε'_pos).mpr hε'_le1
    have hlog_le : Real.log (1 / ε') ≤ (L_ε : ℝ) := Nat.le_ceil _
    have h2_ge : Real.exp 1 ≤ (4 : ℝ) := by have := Real.exp_one_lt_d9; linarith
    calc 1 / ε' = Real.exp (Real.log (1 / ε')) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (L_ε : ℝ) := Real.exp_le_exp.mpr hlog_le
      _ = (Real.exp 1) ^ L_ε := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (4 : ℝ) ^ L_ε := pow_le_pow_left₀ (Real.exp_pos 1).le h2_ge L_ε
      _ = (2 : ℝ) ^ (2 * L_ε) := by rw [pow_mul]; norm_num
  have hb_le : b ≤ 2 * L_M + 2 * L_ε + 6 := by
    have hM_le : (M : ℝ) + 1 ≤ (2 : ℝ) ^ L_M := by
      have h1 : ℓ + q + 2 ≤ 2 ^ L_M := Nat.le_pow_clog (by decide : 1 < 2) _
      have h2 : ((ℓ + q + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ L_M := by exact_mod_cast h1
      have h3 : (M : ℝ) + 2 ≤ ((ℓ + q + 2 : ℕ) : ℝ) := by dsimp [M]; push_cast; linarith
      linarith
    have hmin_eq : min ε2 1 = ε' / 2 := min_eq_left (by dsimp [ε2]; linarith)
    have harg : (2 : ℝ) * ((M : ℝ) + 1) ^ 2 / min ε2 1 ≤ (2 : ℝ) ^ (2 + 2 * L_M + 2 * L_ε) := by
      rw [hmin_eq]
      have hrew : (2 : ℝ) * ((M : ℝ) + 1) ^ 2 / (ε' / 2) = 4 * ((M : ℝ) + 1) ^ 2 * (1 / ε') := by
        ring
      have hpow : (2 : ℝ) ^ (2 + 2 * L_M + 2 * L_ε) =
          4 * ((2 : ℝ) ^ L_M) ^ 2 * (2 : ℝ) ^ (2 * L_ε) := by
        rw [pow_add, pow_add, mul_comm 2 L_M, pow_mul]; norm_num
      rw [hrew, hpow]
      gcongr
    exact (clog_two_ceil_add_two_le harg).trans (by omega)
  have hs_le : s ≤ 2 ^ 10 * (logM + 10) * (L_M + q + L_ε + 1) * (L_M + L_ε + 1) +
      4 * Nat.clog 2 (Nat.clog 2 (n + 2) + 2) := by
    set A := L_M + L_ε + 1
    set C := L_M + q + L_ε + 1
    have hA1 : 1 ≤ A := by omega
    have hC1 : 1 ≤ C := by omega
    have hb_A : b ≤ 6 * A := by omega
    have hn0_C : n0 ≤ 16 * (logM + 10) * C := by
      dsimp [n0]
      have h4 : 2 * logM ≤ 2 * logM * C := Nat.le_mul_of_pos_right _ hC1
      have h5 : 8 * (logM + 10) * C = 8 * logM * C + 80 * C := by ring
      have h6 : 2 * logM * C ≤ 8 * logM * C := Nat.mul_le_mul_right _ (by omega)
      have h7 : b + q + 2 * L_ε + 6 ≤ 80 * C := by omega
      have h8 : 16 * (logM + 10) * C = 2 * (8 * (logM + 10) * C) := by ring
      omega
    have hsN_le : sN ≤ 20 * n0 * A := by
      dsimp [sN]
      have h1 : b * (3 * n0 - 1) ≤ (6 * A) * (3 * n0) :=
        Nat.mul_le_mul hb_A (Nat.sub_le _ _)
      have h2 : n0 ≤ 2 * n0 * A := by
        calc n0 ≤ 2 * n0 := by omega
          _ ≤ 2 * n0 * A := Nat.le_mul_of_pos_right _ hA1
      have h3 : 6 * A * (3 * n0) = 18 * n0 * A := by ring
      linarith
    have hsN_bound : sN ≤ 320 * (logM + 10) * C * A := by
      calc sN ≤ 20 * n0 * A := hsN_le
        _ ≤ 20 * (16 * (logM + 10) * C) * A :=
            Nat.mul_le_mul_right A (Nat.mul_le_mul_left 20 hn0_C)
        _ = 320 * (logM + 10) * C * A := by ring
    have hsH_bound : 12 * b + 24 ≤ 100 * (logM + 10) * C * A := by
      have h1 : 12 * b + 24 ≤ 100 * A := by omega
      have h3 : 100 ≤ 100 * (logM + 10) * C := by
        have : 1 ≤ (logM + 10) * C := Nat.mul_pos (by omega) hC1
        have h4 : 100 * 1 ≤ 100 * ((logM + 10) * C) := Nat.mul_le_mul_left 100 this
        linarith
      exact h1.trans (Nat.mul_le_mul_right A h3)
    have hsum : 100 * (logM + 10) * C * A + 320 * (logM + 10) * C * A ≤
        2 ^ 10 * (logM + 10) * C * A := by
      set Z := (logM + 10) * C * A
      have h1 : 100 * (logM + 10) * C * A = 100 * Z := by dsimp [Z]; ring
      have h2 : 320 * (logM + 10) * C * A = 320 * Z := by dsimp [Z]; ring
      have h3 : 2 ^ 10 * (logM + 10) * C * A = 1024 * Z := by dsimp [Z]; ring
      rw [h1, h2, h3]; omega
    calc s = sH + sN := rfl
      _ ≤ (12 * b + 4 * Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 24) + sN :=
          Nat.add_le_add_right hsH_le _
      _ = (12 * b + 24) + sN + 4 * Nat.clog 2 (Nat.clog 2 (n + 2) + 2) := by ring
      _ ≤ 100 * (logM + 10) * C * A + 320 * (logM + 10) * C * A +
            4 * Nat.clog 2 (Nat.clog 2 (n + 2) + 2) := by gcongr
      _ ≤ _ := Nat.add_le_add_right hsum _
  refine ⟨s, P, hs_le, fun B => ?_⟩
  simp only [foolsFn_iff]
  let activeSet : Finset (Fin n) := B.spill ∪ Finset.univ.biUnion B.blocks
  have hactive_card : activeSet.card ≤ M := by
    calc activeSet.card ≤ B.spill.card + (Finset.univ.biUnion B.blocks).card :=
          Finset.card_union_le _ _
      _ ≤ q + ∑ i : Fin ℓ, (B.blocks i).card :=
          Nat.add_le_add B.card_spill Finset.card_biUnion_le
      _ ≤ q + ∑ _i : Fin ℓ, 1 :=
        Nat.add_le_add_left (Finset.sum_le_sum fun i _ => B.card_blocks i) _
      _ = M := by simp [M, add_comm]
  have hgood_hash : ∀ (h : Fin n → Fin N), Set.InjOn h (activeSet : Set (Fin n)) →
      dist ((genDist genNisan).map fun x => B.eval (x ∘ h)) ((uniformBits n).map B.eval) ≤ ε2 := by
    intro h hinj
    let B' : BlockProduct N ℓ 1 q G :=
      { spill := B.spill.image h
        card_spill := Finset.card_image_le.trans B.card_spill
        blocks := fun j => (B.blocks j).image h
        card_blocks := fun j => Finset.card_image_le.trans (B.card_blocks j)
        pairwise_disjoint := fun j₁ j₂ hj => by
          dsimp only
          rw [Finset.disjoint_left]
          intro y hy₁ hy₂
          rcases Finset.mem_image.mp hy₁ with ⟨a₁, ha₁, rfl⟩
          rcases Finset.mem_image.mp hy₂ with ⟨a₂, ha₂, hEq⟩
          have ha1_act : a₁ ∈ activeSet :=
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ _, ha₁⟩)
          have ha2_act : a₂ ∈ activeSet :=
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ _, ha₂⟩)
          have heqa : a₁ = a₂ := hinj ha1_act ha2_act hEq.symm
          exact Finset.disjoint_left.mp (B.pairwise_disjoint hj) ha₁ (heqa ▸ ha₂)
        disjoint_spill := fun j => by
          rw [Finset.disjoint_left]
          intro y hy₁ hy₂
          rcases Finset.mem_image.mp hy₁ with ⟨a₁, ha₁, rfl⟩
          rcases Finset.mem_image.mp hy₂ with ⟨a₂, ha₂, hEq⟩
          have ha1_act : a₁ ∈ activeSet := Finset.mem_union_left _ ha₁
          have ha2_act : a₂ ∈ activeSet :=
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ha₂⟩)
          have heqa : a₁ = a₂ := hinj ha1_act ha2_act hEq.symm
          exact Finset.disjoint_left.mp (B.disjoint_spill j) ha₁ (heqa ▸ ha₂)
        spillPrefix := fun a => B.spillPrefix fun y => a ⟨h y.1, Finset.mem_image_of_mem h y.2⟩
        spillAfter := fun j a => B.spillAfter j fun y => a ⟨h y.1, Finset.mem_image_of_mem h y.2⟩
        blockFn := fun j a => B.blockFn j fun y => a ⟨h y.1, Finset.mem_image_of_mem h y.2⟩ }
    have hB'_eval : ∀ x : BitString N, B'.eval x = B.eval (x ∘ h) := fun _ => rfl
    -- `(uniformBits N).map B'.eval = (uniformBits n).map B.eval` since `h` is injective on
    -- `activeSet`.
    have hunif_eq : (uniformBits N).map B'.eval = (uniformBits n).map B.eval := by
      have hB_dep : ∀ x₁ x₂ : BitString n, activeSet.restrict x₁ = activeSet.restrict x₂ →
          B.eval x₁ = B.eval x₂ := by
        intro x₁ x₂ heq
        simp only [BlockProduct.eval_eq_prod]
        have hsp : B.spill.restrict x₁ = B.spill.restrict x₂ := by
          funext ⟨i, hi⟩
          exact congrFun heq ⟨i, Finset.mem_union_left _ hi⟩
        rw [hsp]
        congr 1; congr 1
        refine List.map_congr_left fun j _ => ?_
        have hbj : (B.blocks j).restrict x₁ = (B.blocks j).restrict x₂ := by
          funext ⟨i, hi⟩
          exact congrFun heq ⟨i, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_univ _, hi⟩)⟩
        rw [hbj]
      let evalOn (v : activeSet → Bool) : G :=
        B.eval (fun i => if hi : i ∈ activeSet then v ⟨i, hi⟩ else false)
      have hfac_n : ∀ x : BitString n, B.eval x = evalOn (activeSet.restrict x) := fun x =>
        hB_dep x _ (by funext ⟨i, hi⟩; simp [Finset.restrict, hi])
      have hfac_N : ∀ x : BitString N, B'.eval x = evalOn (activeSet.restrict (x ∘ h)) :=
        fun x => by
        rw [hB'_eval, hfac_n]
      have hmarg_n : (uniformBits n).map activeSet.restrict =
          PMF.uniformOfFintype (activeSet → Bool) :=
        uniformBits_map_comp_inj Subtype.val Subtype.val_injective
      have hmarg_N : (uniformBits N).map (fun x => activeSet.restrict (x ∘ h)) =
          PMF.uniformOfFintype (activeSet → Bool) :=
        uniformBits_map_comp_inj (fun a : activeSet => h a.1) fun a₁ a₂ heq =>
          Subtype.ext (hinj a₁.2 a₂.2 heq)
      have h1 : (uniformBits n).map B.eval =
        ((uniformBits n).map activeSet.restrict).map evalOn := by
        rw [PMF.map_comp]; congr 1; exact funext hfac_n
      have h2 : (uniformBits N).map B'.eval =
          ((uniformBits N).map fun x => activeSet.restrict (x ∘ h)).map evalOn := by
        rw [PMF.map_comp]; congr 1; exact funext hfac_N
      rw [h1, h2, hmarg_n, hmarg_N]
    rw [← hunif_eq]
    have hfun : (fun x : BitString N => B.eval (x ∘ h)) = B'.eval :=
      funext fun x => (hB'_eval x).symm
    rw [hfun]
    have hunif_pad :
        (uniformBits (2 ^ b * n0)).map (fun y => B'.eval (fun j : Fin N => y (Fin.castLE hNL j))) =
        (uniformBits N).map B'.eval := by
      have hproj : (uniformBits (2 ^ b * n0)).map (fun y (j : Fin N) => y (Fin.castLE hNL j)) =
          uniformBits N :=
        uniformBits_map_comp_inj (Fin.castLE hNL) (Fin.castLE_injective hNL)
      rw [← hproj, PMF.map_comp]; rfl
    rw [← hunif_pad]
    -- Apply Nisan's generator bound pointwise to each `g₀ : G`!
    rw [Cslib.Probability.PMF.dist_eq]
    have hpt : ∀ g₀ : G,
        |(((genDist genNisan).map B'.eval) g₀).toReal -
          (((uniformBits (2 ^ b * n0)).map
            fun y => B'.eval (fun j : Fin N => y (Fin.castLE hNL j))) g₀).toReal| ≤
        ((2 : ℝ) ^ b - 1) * ((m : ℝ) * (2 : ℝ) ^ q) / (2 * Real.sqrt ((2 : ℝ) ^ n0)) := by
      intro g₀
      obtain ⟨P_g, hP_g⟩ := exists_robp_of_comm_blockProduct hNL B' g₀
      have hnisan := abs_dens_eval_bitGenerator_sub_le n0 b P_g
      have hcardS : Fintype.card (G × BitString q) = m * 2 ^ q := by
        simp [m, Fintype.card_prod]
      rw [hcardS] at hnisan
      -- Connect `PMF.map` probabilities to `dens`!
      have hlhs : (((genDist genNisan).map B'.eval) g₀).toReal =
          (dens {z : BitSeed n0 b | P_g.eval (bitGenerator n0 b z) = true} : ℝ) := by
        rw [← map_bitGenerator_eq_dens eSeed P_g]
        congr 1
        simp only [genDist_eq_map, PMF.map_comp, PMF.map_apply, Function.comp_apply, tsum_fintype]
        refine Finset.sum_congr rfl fun uN _ => ?_
        have hiff : g₀ = B'.eval (genNisan uN) ↔
            true = P_g.eval (bitGenerator n0 b (eSeed uN)) := by
          rw [hP_g, eq_comm (a := true), decide_eq_true_eq, eq_comm]
        by_cases h0 : g₀ = B'.eval (genNisan uN)
        · simp only [h0, hiff.mp h0, ↓reduceIte]
        · simp only [h0, mt hiff.mpr h0, ↓reduceIte]
      have hrhs : (((uniformBits (2 ^ b * n0)).map
            fun y => B'.eval (fun j : Fin N => y (Fin.castLE hNL j))) g₀).toReal =
          (dens {y : BitString (2 ^ b * n0) | P_g.eval y = true} : ℝ) := by
        rw [← map_uniformBits_eq_dens P_g]
        congr 1
        simp only [PMF.map_apply, tsum_fintype]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hiff : g₀ = B'.eval (fun j : Fin N => y (Fin.castLE hNL j)) ↔
            true = P_g.eval y := by
          rw [hP_g, eq_comm (a := true), decide_eq_true_eq, eq_comm]
        by_cases h0 : g₀ = B'.eval (fun j : Fin N => y (Fin.castLE hNL j))
        · simp only [h0, hiff.mp h0, ↓reduceIte]
        · simp only [h0, mt hiff.mpr h0, ↓reduceIte]
      rw [hlhs, hrhs]
      simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hnisan
    -- Sum over `g₀ : G` and show `≤ ε2`!
    have hsum_le : (∑ g₀ : G,
        |(((genDist genNisan).map B'.eval) g₀).toReal -
          (((uniformBits (2 ^ b * n0)).map
            fun y => B'.eval (fun j : Fin N => y (Fin.castLE hNL j))) g₀).toReal|) / 2 ≤
        (m : ℝ) * ((2 : ℝ) ^ b * ((m : ℝ) * (2 : ℝ) ^ q)) / (4 * Real.sqrt ((2 : ℝ) ^ n0)) := by
      have h1 : ∑ g₀ : G,
          |(((genDist genNisan).map B'.eval) g₀).toReal -
            (((uniformBits (2 ^ b * n0)).map
              fun y => B'.eval (fun j : Fin N => y (Fin.castLE hNL j))) g₀).toReal| ≤
          (m : ℝ) * (((2 : ℝ) ^ b - 1) * ((m : ℝ) * (2 : ℝ) ^ q) /
            (2 * Real.sqrt ((2 : ℝ) ^ n0))) := by
        calc _ ≤ ∑ _g₀ : G,
                ((2 : ℝ) ^ b - 1) * ((m : ℝ) * (2 : ℝ) ^ q) / (2 * Real.sqrt ((2 : ℝ) ^ n0)) :=
              Finset.sum_le_sum fun g₀ _ => hpt g₀
          _ = (m : ℝ) * _ := by simp [m]
      have h2 : (m : ℝ) * (((2 : ℝ) ^ b - 1) * ((m : ℝ) * (2 : ℝ) ^ q) /
            (2 * Real.sqrt ((2 : ℝ) ^ n0))) / 2 ≤
          (m : ℝ) * ((2 : ℝ) ^ b * ((m : ℝ) * (2 : ℝ) ^ q)) / (4 * Real.sqrt ((2 : ℝ) ^ n0)) := by
        have hsub : (2 : ℝ) ^ b - 1 ≤ (2 : ℝ) ^ b := by linarith
        have hrew : (m : ℝ) * (((2 : ℝ) ^ b - 1) * ((m : ℝ) * (2 : ℝ) ^ q) /
            (2 * Real.sqrt ((2 : ℝ) ^ n0))) / 2 =
            (m : ℝ) * (((2 : ℝ) ^ b - 1) * ((m : ℝ) * (2 : ℝ) ^ q)) /
              (4 * Real.sqrt ((2 : ℝ) ^ n0)) := by ring
        rw [hrew]
        gcongr
      exact (div_le_div_of_nonneg_right h1 (by norm_num)).trans h2
    refine hsum_le.trans ?_
    have hsqrt_eq : Real.sqrt ((2 : ℝ) ^ n0) = (2 : ℝ) ^ (b + q + 2 * logM + 2 * L_ε + 6) := by
      dsimp [n0]
      rw [mul_comm 2, pow_mul, Real.sqrt_sq (by positivity)]
    have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ logM := by
      have h1 : m + 2 ≤ 2 ^ Nat.clog 2 (m + 2) := Nat.le_pow_clog (by decide : 1 < 2) _
      have h2 : 2 ^ Nat.clog 2 (m + 2) ≤ 2 ^ logM :=
        Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
      have h3 : ((m + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ logM := by exact_mod_cast h1.trans h2
      push_cast at h3; linarith
    rw [hsqrt_eq, div_le_iff₀ (by positivity)]
    have hpow_rhs : (2 : ℝ) ^ (b + q + 2 * logM + 2 * L_ε + 6) =
        (2 : ℝ) ^ b * (2 : ℝ) ^ q * ((2 : ℝ) ^ logM) ^ 2 * (2 : ℝ) ^ (2 * L_ε) * 64 := by
      rw [pow_add, pow_add, pow_add, pow_add, mul_comm 2 logM, pow_mul]; norm_num
    have hnum_le : (m : ℝ) * ((2 : ℝ) ^ b * ((m : ℝ) * (2 : ℝ) ^ q)) ≤
        (2 : ℝ) ^ b * (2 : ℝ) ^ q * ((2 : ℝ) ^ logM) ^ 2 := by
      have hrew : (m : ℝ) * ((2 : ℝ) ^ b * ((m : ℝ) * (2 : ℝ) ^ q)) =
          (2 : ℝ) ^ b * (2 : ℝ) ^ q * (m : ℝ) ^ 2 := by ring
      rw [hrew]; gcongr
    have hε_mul : (1 : ℝ) ≤ ε' * (2 : ℝ) ^ (2 * L_ε) := by
      have := (div_le_iff₀ hε'_pos).mp hinv_ε_le
      linarith
    have hpos_base : (0 : ℝ) ≤ (2 : ℝ) ^ b * (2 : ℝ) ^ q * ((2 : ℝ) ^ logM) ^ 2 := by positivity
    calc (m : ℝ) * ((2 : ℝ) ^ b * ((m : ℝ) * (2 : ℝ) ^ q))
        ≤ (2 : ℝ) ^ b * (2 : ℝ) ^ q * ((2 : ℝ) ^ logM) ^ 2 * 1 := by linarith
      _ ≤ (2 : ℝ) ^ b * (2 : ℝ) ^ q * ((2 : ℝ) ^ logM) ^ 2 * (ε' * (2 : ℝ) ^ (2 * L_ε)) :=
          mul_le_mul_of_nonneg_left hε_mul hpos_base
      _ ≤ ε2 * (4 * (2 : ℝ) ^ (b + q + 2 * logM + 2 * L_ε + 6)) := by
          rw [hpow_rhs]; dsimp [ε2]
          have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ b * (2 : ℝ) ^ q * ((2 : ℝ) ^ logM) ^ 2 *
              (ε' * (2 : ℝ) ^ (2 * L_ε)) := by positivity
          linarith
  have havg :
      dist ((genDist P).map B.eval) ((uniformBits n).map B.eval) ≤
      ∑ uH : BitString sH, ((uniformBits sH) uH).toReal *
        dist ((genDist genNisan).map fun x => B.eval (x ∘ H uH)) ((uniformBits n).map B.eval) := by
    let eSplitH : BitString s ≃ BitString sH × BitString sN :=
      { toFun := fun u => (fun j => u ⟨j.1, by omega⟩, fun j => u ⟨sH + j.1, by omega⟩)
        invFun := fun p idx =>
          if h : idx.1 < sH then p.1 ⟨idx.1, h⟩ else p.2 ⟨idx.1 - sH, by omega⟩
        left_inv := fun u => by
          funext idx; by_cases h : idx.1 < sH
          · simp [h]
          · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun ⟨uH, uN⟩ => by
          apply Prod.ext
          · funext j; simp [j.2]
          · funext j
            have hnot : ¬ (sH + j.1 < sH) := by omega
            simp only [hnot, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega }
    have hP_prob : ∀ g : G,
        (((genDist P).map B.eval) g).toReal =
        ∑ uH : BitString sH, ((uniformBits sH) uH).toReal *
          (((genDist genNisan).map fun x => B.eval (x ∘ H uH)) g).toReal := by
      intro g
      simp only [genDist_eq_map, PMF.map_comp, PMF.map_apply, uniformBits_eq_uniformOfFintype,
        PMF.uniformOfFintype_apply,
        tsum_fintype, Function.comp_apply]
      have hcard_s : (Fintype.card (BitString s) : ENNReal) =
          (Fintype.card (BitString sH) : ENNReal) * (Fintype.card (BitString sN) : ENNReal) := by
        have := Fintype.card_congr eSplitH; rw [Fintype.card_prod] at this; exact_mod_cast this
      rw [hcard_s, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
      rw [ENNReal.toReal_sum (fun _ _ => by
        split_ifs
        · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by positivity))
            (ENNReal.inv_ne_top.mpr (by positivity))
        · exact ENNReal.zero_ne_top)]
      rw [← Equiv.sum_comp eSplitH.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun uH _ => ?_
      trans (∑ uN : BitString sN,
          (if g = B.eval (P (eSplitH.symm (uH, uN))) then
            ((Fintype.card (BitString sH) : ENNReal)⁻¹ *
              (Fintype.card (BitString sN) : ENNReal)⁻¹).toReal
          else 0))
      · refine Finset.sum_congr rfl fun uN _ => by split_ifs <;> simp
      rw [ENNReal.toReal_sum (fun _ _ => by
        split_ifs
        · exact ENNReal.inv_ne_top.mpr (by positivity)
        · exact ENNReal.zero_ne_top), Finset.mul_sum]
      refine Finset.sum_congr rfl fun uN _ => ?_
      have heq : B.eval (P (eSplitH.symm (uH, uN))) = B.eval (genNisan uN ∘ H uH) := by
        congr 1; funext i
        dsimp only [P, eSplitH, Equiv.coe_fn_symm_mk, Function.comp_apply]
        have h1 : (fun j : Fin sH => if h : j.1 < sH then uH ⟨j.1, h⟩
            else uN ⟨j.1 - sH, by omega⟩) = uH := by funext j; simp [j.2]
        have h2 : (fun j : Fin sN => if h : sH + j.1 < sH then uH ⟨sH + j.1, h⟩
            else uN ⟨sH + j.1 - sH, by omega⟩) = uN := by
          funext j
          have hnot : ¬ (sH + j.1 < sH) := by omega
          simp only [hnot, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
        rw [h1, h2]
      rw [heq]
      split_ifs
      · rw [ENNReal.toReal_mul]
      · simp
    rw [Cslib.Probability.PMF.dist_eq]
    have hsum1 : ∑ uH : BitString sH, ((uniformBits sH) uH).toReal = 1 :=
      Cslib.Probability.PMF.sum_toReal _
    calc (∑ g : G,
            |(((genDist P).map B.eval) g).toReal - (((uniformBits n).map B.eval) g).toReal|) / 2
        = (∑ g : G, |∑ uH : BitString sH, ((uniformBits sH) uH).toReal *
            ((((genDist genNisan).map fun x => B.eval (x ∘ H uH)) g).toReal -
             (((uniformBits n).map B.eval) g).toReal)|) / 2 := by
          congr 1
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [hP_prob g]
          have hsub : ∑ uH : BitString sH, ((uniformBits sH) uH).toReal *
              ((((genDist genNisan).map fun x => B.eval (x ∘ H uH)) g).toReal -
               (((uniformBits n).map B.eval) g).toReal) =
              (∑ uH : BitString sH, ((uniformBits sH) uH).toReal *
                (((genDist genNisan).map fun x => B.eval (x ∘ H uH)) g).toReal) -
              (((uniformBits n).map B.eval) g).toReal := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
          rw [hsub]
      _ ≤ (∑ g : G, ∑ uH : BitString sH, ((uniformBits sH) uH).toReal *
            |(((genDist genNisan).map fun x => B.eval (x ∘ H uH)) g).toReal -
             (((uniformBits n).map B.eval) g).toReal|) / 2 := by
          gcongr with g _
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun uH _ => ?_)
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ = ∑ uH : BitString sH, ((uniformBits sH) uH).toReal *
            dist ((genDist genNisan).map fun x => B.eval (x ∘ H uH)) ((uniformBits n).map B.eval)
              := by
          rw [Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl fun uH _ => ?_
          rw [← Finset.mul_sum, mul_div_assoc, Cslib.Probability.PMF.dist_eq]
  have hbad : (∑ uH : BitString sH with ¬ Set.InjOn (H uH) (activeSet : Set (Fin n)),
      ((uniformBits sH) uH).toReal) ≤ ε2 := hH_inj activeSet hactive_card
  have hsum_uH : ∑ uH : BitString sH, ((uniformBits sH) uH).toReal = 1 :=
    Cslib.Probability.PMF.sum_toReal _
  have hsplit :
      ∑ uH : BitString sH, ((uniformBits sH) uH).toReal *
        dist ((genDist genNisan).map fun x => B.eval (x ∘ H uH)) ((uniformBits n).map B.eval) ≤
          ε' := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun uH : BitString sH => Set.InjOn (H uH) (activeSet : Set (Fin n)))]
    have hgood_sum :
        ∑ uH ∈ Finset.univ.filter (fun uH : BitString sH =>
            Set.InjOn (H uH) (activeSet : Set (Fin n))),
          ((uniformBits sH) uH).toReal *
            dist ((genDist genNisan).map fun x => B.eval (x ∘ H uH)) ((uniformBits n).map B.eval) ≤
        ε2 := by
      calc _ ≤ ∑ uH ∈ Finset.univ.filter (fun uH : BitString sH =>
              Set.InjOn (H uH) (activeSet : Set (Fin n))),
              ((uniformBits sH) uH).toReal * ε2 :=
            Finset.sum_le_sum fun uH huH =>
              mul_le_mul_of_nonneg_left (hgood_hash (H uH) (Finset.mem_filter.mp huH).2)
                ENNReal.toReal_nonneg
        _ = (∑ uH ∈ Finset.univ.filter (fun uH : BitString sH =>
              Set.InjOn (H uH) (activeSet : Set (Fin n))), ((uniformBits sH) uH).toReal) * ε2 := by
            rw [← Finset.sum_mul]
        _ ≤ 1 * ε2 := by
            gcongr
            calc _ ≤ ∑ uH : BitString sH, ((uniformBits sH) uH).toReal :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
              _ = 1 := hsum_uH
        _ = ε2 := one_mul _
    have hbad_sum :
        ∑ uH ∈ Finset.univ.filter (fun uH : BitString sH =>
            ¬ Set.InjOn (H uH) (activeSet : Set (Fin n))),
          ((uniformBits sH) uH).toReal *
            dist ((genDist genNisan).map fun x => B.eval (x ∘ H uH)) ((uniformBits n).map B.eval) ≤
        ε2 := by
      calc _ ≤ ∑ uH ∈ Finset.univ.filter (fun uH : BitString sH =>
              ¬ Set.InjOn (H uH) (activeSet : Set (Fin n))),
              ((uniformBits sH) uH).toReal * 1 :=
            Finset.sum_le_sum fun uH _ =>
              mul_le_mul_of_nonneg_left (Cslib.Probability.PMF.dist_le_one _ _)
                ENNReal.toReal_nonneg
        _ = ∑ uH : BitString sH with ¬ Set.InjOn (H uH) (activeSet : Set (Fin n)),
              ((uniformBits sH) uH).toReal := by simp
        _ ≤ ε2 := hbad
    dsimp [ε2] at hgood_sum hbad_sum
    linarith
  exact (havg.trans hsplit).trans hε'_le

end Papers.arxiv_2506_01832
