module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.CatalyticHashCompressMachine
public import Papers.arxiv_2512_09374.CatalyticComposition

/-!
# Compiled Catalytic Hash-Compression Theorem Suite (`Alg. 1–3`)

This module packages `hashCompMachine_run_spec` (`CatalyticHashCompressMachine.lean`) together with
`CatalyticImplicitOracleMachine.compile_CTISPFunWithOracle_polyTime`,
`CatalyticImplicitOracleMachine.compile_elim_CTISPFun_log2_sq`, and
`CatalyticImplicitOracleMachine.compile_elim_CSPACEFun_log2_sq` into four direct black-box export
theorems used by both `ReachabilityCatalytic.lean` (`thm:nl`, `cor:nl`) and
`CircuitCatalytic.lean` (`thm:cir`, `circuit.tex` Corollary):

1. `hashComp_mem_CTISPWithOracle_of_constructible` — arbitrary real `α ∈ [0, 1/2]` with a
   constructible schedule `ΔFn`.
2. `hashComp_mem_CTISPWithOracle_of_rat` — unconditional for every rational `α ∈ [0, 1/2]`.
3. `hashComp_elim_CTISP_log2_sq` — oracle elimination at `α = 0` into `CTISP[poly, log, log²]`.
4. `hashComp_elim_CSPACE_log2_sq` — oracle elimination at `α = 0` into `CSPACE[log, log²]`.
-/

namespace Papers.arxiv_2512_09374

public section

open Turing.MultiTapeTM

private theorem two_pow_c_log2_le (c n : ℕ) :
    2 ^ (c * (Nat.log2 n + 1)) ≤ 2 ^ c * (n + 1) ^ c := by
  have hp : 2 ^ Nat.log2 n ≤ n + 1 := by
    by_cases h0 : n = 0
    · simp [h0]
    · exact (Nat.log2_self_le h0).trans (Nat.le_succ n)
  calc 2 ^ (c * (Nat.log2 n + 1))
      = (2 * 2 ^ Nat.log2 n) ^ c := by rw [Nat.mul_comm, pow_mul, pow_succ', mul_comm]
    _ ≤ (2 * (n + 1)) ^ c := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hp) c
    _ = 2 ^ c * (n + 1) ^ c := mul_pow 2 (n + 1) c

private noncomputable def hcPCatBound (c dL : ℕ) : Polynomial ℕ :=
  Polynomial.C ((c + 1) * c * (dL + 1)) * (Polynomial.X + Polynomial.C 1) ^ 2

private noncomputable def hcPTime (c dL : ℕ) : Polynomial ℕ :=
  (Polynomial.X + Polynomial.C 1) +
    Polynomial.C ((2 * c + 3) * dL + 4) * (Polynomial.X + Polynomial.C 1) *
      (Polynomial.C (2 ^ c) * (Polynomial.X + Polynomial.C 1) ^ c +
        Polynomial.C (2 * c + 8) * (Polynomial.X + Polynomial.C 1))

private noncomputable def hcPQlen (c dL : ℕ) : Polynomial ℕ :=
  Polynomial.C (600 * (c + 2) * (dL + 1) + dL * c + 2) * (Polynomial.X + Polynomial.C 1) ^ 2

private noncomputable def hcPPos (c dL : ℕ) : Polynomial ℕ := Polynomial.X + hcPCatBound c dL

private theorem hc_qreader_mono {c : ℕ} {ℓFn ΔFn : ℕ → ℕ} {x : List Bool} {c1 PosMax P2 : ℕ}
    {qWord : HCState → (Fin c1 → Bool) → List Bool} {st : HCState} {τ : Fin c1 → Bool} {S : ℕ}
    (hqr : (hashCompMachine c ℓFn ΔFn).QReaderSpecAt encHCQState x qWord st τ 1 S PosMax)
    (hPos : PosMax ≤ P2) :
    (hashCompMachine c ℓFn ΔFn).QReaderSpecAt encHCQState x qWord st τ
      ((Polynomial.C 1 : Polynomial ℕ).eval x.length) S P2 := by
  intro pos hpos
  obtain ⟨tq, htq, h1, h2, h3, h4, h5⟩ := hqr pos hpos
  exact ⟨tq, htq.trans (by simp), h1, h2, h3, h4,
    fun i hi => ⟨(h5 i hi).1, (h5 i hi).2.1.trans hPos, (h5 i hi).2.2⟩⟩

private theorem hc_poly_bounds {c dL n q t c1 : ℕ}
    (hq : q ≤ dL * (Nat.log2 n + 1))
    (ht : t ≤ (c + 1) * dL * (Nat.log2 n + 1))
    (hc1 : c1 ≤ (c + 1) * c * (dL + 1) * (n + 1) ^ 2) :
    let L := Nat.log2 n + 1
    let b := c * L
    (n + 1) + (2 * t + q + 4) * (2 ^ b + 2 * b + 8) ≤ (hcPTime c dL).eval n ∧
    (2 * (300 * (c + 2) * (dL + 1) * L) + 1) + n + q * b ≤ (hcPQlen c dL).eval n ∧
    n + c1 ≤ (hcPPos c dL).eval n := by
  intro L b
  have hL_le : L ≤ n + 1 := by
    have := Nat.log2_le_self n; dsimp only [L]; omega
  have h1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hsq : n + 1 ≤ (n + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ h1
  refine ⟨?_, ?_, ?_⟩
  · have hA : 2 * t + q + 4 ≤ ((2 * c + 3) * dL + 4) * (n + 1) := by
      have h2t : 2 * t ≤ 2 * (c + 1) * dL * (n + 1) := by
        calc 2 * t ≤ 2 * ((c + 1) * dL * L) := Nat.mul_le_mul_left 2 ht
          _ = 2 * (c + 1) * dL * L := by ring
          _ ≤ 2 * (c + 1) * dL * (n + 1) := Nat.mul_le_mul_left _ hL_le
      have hq' : q ≤ dL * (n + 1) := hq.trans (Nat.mul_le_mul_left dL hL_le)
      have h4 : 4 ≤ 4 * (n + 1) := Nat.le_mul_of_pos_right 4 h1
      have hexp : ((2 * c + 3) * dL + 4) * (n + 1) =
          2 * (c + 1) * dL * (n + 1) + dL * (n + 1) + 4 * (n + 1) := by ring
      omega
    have hB : 2 ^ b + 2 * b + 8 ≤ 2 ^ c * (n + 1) ^ c + (2 * c + 8) * (n + 1) := by
      have hp := two_pow_c_log2_le c n
      have h2b : 2 * b + 8 ≤ (2 * c + 8) * (n + 1) := by
        have h1' : 2 * b ≤ 2 * c * (n + 1) := by
          calc 2 * b = 2 * c * L := by dsimp only [b]; ring
            _ ≤ 2 * c * (n + 1) := Nat.mul_le_mul_left _ hL_le
        have h8 : 8 ≤ 8 * (n + 1) := Nat.le_mul_of_pos_right 8 h1
        have : (2 * c + 8) * (n + 1) = 2 * c * (n + 1) + 8 * (n + 1) := by ring
        omega
      dsimp only [b, L] at hp h2b ⊢; omega
    have hmul := Nat.mul_le_mul hA hB
    have hev : (hcPTime c dL).eval n = (n + 1) + ((2 * c + 3) * dL + 4) * (n + 1) *
        (2 ^ c * (n + 1) ^ c + (2 * c + 8) * (n + 1)) := by simp [hcPTime]
    rw [hev]; omega
  · have hqb : q * b ≤ dL * c * (n + 1) ^ 2 := by
      have h1' : q * b ≤ (dL * L) * (c * L) := Nat.mul_le_mul hq le_rfl
      have h2' : (dL * L) * (c * L) = dL * c * L ^ 2 := by ring
      rw [h2'] at h1'
      exact h1'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL_le 2))
    have hhdr : 2 * (300 * (c + 2) * (dL + 1) * L) ≤ 600 * (c + 2) * (dL + 1) * (n + 1) ^ 2 := by
      calc 2 * (300 * (c + 2) * (dL + 1) * L) = 600 * (c + 2) * (dL + 1) * L := by ring
        _ ≤ 600 * (c + 2) * (dL + 1) * (n + 1) ^ 2 :=
            Nat.mul_le_mul_left _ (hL_le.trans hsq)
    have h1n : 1 + n ≤ 2 * (n + 1) ^ 2 := by omega
    have hev : (hcPQlen c dL).eval n = (600 * (c + 2) * (dL + 1) + dL * c + 2) * (n + 1) ^ 2 := by
      simp [hcPQlen]
    have hexp : (600 * (c + 2) * (dL + 1) + dL * c + 2) * (n + 1) ^ 2 =
        600 * (c + 2) * (dL + 1) * (n + 1) ^ 2 + dL * c * (n + 1) ^ 2 + 2 * (n + 1) ^ 2 := by ring
    rw [hev, hexp]; omega
  · have hev : (hcPPos c dL).eval n = n + (c + 1) * c * (dL + 1) * (n + 1) ^ 2 := by
      simp [hcPPos, hcPCatBound]
    rw [hev]; exact Nat.add_le_add_left hc1 n

/-- **Master catalytic hash-compression compilation (`Alg. 1–3`)** for any real `α ∈ [0, 1/2]`
equipped with a constructible shift-scale schedule `ΔFn`. -/
theorem hashComp_mem_CTISPWithOracle_of_constructible {β : Type} {enc : β ↪ List Bool}
    {L : Set β} (dec : β → Bool) (hdec : ∀ a, a ∈ L ↔ dec a = true)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (c dL : ℕ) (hc : 2 ≤ c) (hdL : 1 ≤ dL)
    (ℓFn ΔFn : ℕ → ℕ)
    (hℓ1 : ∀ n, 1 ≤ ℓFn n) (hℓle : ∀ n, ℓFn n ≤ dL * (Nat.log2 n + 1))
    (hℓS : ComputableInSpace ℓFn encNat encNat (fun n => (encNat n).length + 1))
    (hΔ : IsConstructibleLogAlpha α ΔFn)
    (good : β → List ℕ → ℕ → Bool) (eval : β → List ℕ → Bool)
    (A : Set (List Bool))
    (hA_good : ∀ a hs cand,
      hs.length < (ℓFn (enc a).length + min (ℓFn (enc a).length) (ΔFn (enc a).length) - 1) /
        min (ℓFn (enc a).length) (ΔFn (enc a).length) →
      (∀ h ∈ hs, h < 2 ^ (c * (Nat.log2 (enc a).length + 1))) →
      (hashCompQuery false (enc a) (min (ℓFn (enc a).length) (ΔFn (enc a).length))
        (c * (Nat.log2 (enc a).length + 1)) hs cand ∈ A ↔ good a hs cand = true))
    (hA_eval : ∀ a hs,
      hs.length = (ℓFn (enc a).length + min (ℓFn (enc a).length) (ΔFn (enc a).length) - 1) /
        min (ℓFn (enc a).length) (ΔFn (enc a).length) →
      (∀ h ∈ hs, h < 2 ^ (c * (Nat.log2 (enc a).length + 1))) →
      (hashCompQuery true (enc a) (min (ℓFn (enc a).length) (ΔFn (enc a).length))
        (c * (Nat.log2 (enc a).length + 1)) hs 0 ∈ A ↔ eval a hs = true))
    (heval_sound : ∀ a hs,
      hs.length = (ℓFn (enc a).length + min (ℓFn (enc a).length) (ΔFn (enc a).length) - 1) /
        min (ℓFn (enc a).length) (ΔFn (enc a).length) →
      IsGoodHashPrefix (good a) (c * (Nat.log2 (enc a).length + 1)) hs →
      eval a hs = dec a)
    (hdens : ∀ a hs,
      hs.length < (ℓFn (enc a).length + min (ℓFn (enc a).length) (ΔFn (enc a).length) - 1) /
        min (ℓFn (enc a).length) (ΔFn (enc a).length) →
      IsGoodHashPrefix (good a) (c * (Nat.log2 (enc a).length + 1)) hs →
      ((List.range (2 ^ (c * (Nat.log2 (enc a).length + 1)))).filter
        fun h => !good a hs h).length ≤
        2 ^ (c * (Nat.log2 (enc a).length + 1) - (Nat.log2 (enc a).length + 1))) :
    ∃ p : Polynomial ℕ,
      L ∈ CTISPWithOracle A enc (fun n => p.eval n) Nat.log2 (log2MinusAlpha α) := by
  obtain ⟨hstepOp, hnext, hhalted, hqInit, hqAct, hqNext, hqHalt, hqOut⟩ :=
    hashCompMachine_parts_inSpace c hℓS hΔ.inSpace
  obtain ⟨hΔ1, ⟨cf, hcf1, hcf⟩, _⟩ := hΔ
  let c1A := (c + 1) * c * (dL + 1)
  let cB : ℕ → ℕ := fun n => c1A * log2MinusAlpha α n
  let pCatBound := hcPCatBound c dL
  let pTime := hcPTime c dL
  let pQlen := hcPQlen c dL
  let pTq : Polynomial ℕ := Polynomial.C 1
  let pPos := hcPPos c dL
  let cS := 4000 * (c + 2) * (dL + 1) + 4000
  have hcB_le : ∀ n, cB n ≤ pCatBound.eval n := fun n => by
    have h1 := log2MinusAlpha_le_sq hα0 n
    have h2 : (Nat.log2 n + 1) ^ 2 ≤ (n + 1) ^ 2 :=
      Nat.pow_le_pow_left (by have := Nat.log2_le_self n; omega) 2
    have hev : pCatBound.eval n = c1A * (n + 1) ^ 2 := by simp [pCatBound, hcPCatBound, c1A]
    rw [hev]; exact Nat.mul_le_mul_left c1A (h1.trans h2)
  obtain ⟨pOut, hfun⟩ :=
    (hashCompMachine c ℓFn ΔFn).compile_CTISPFunWithOracle_polyTime (α := β) (β := Bool)
      (enc := enc) (encOut := encBool) (A := A) (f := dec) (cB := cB)
      hstepOp hnext hhalted hqInit hqAct hqNext hqHalt hqOut
      pCatBound pTime pQlen pTq pPos cS hcB_le (fun a => hcVirtualQuery (enc a)) fun a τ => by
    have hsc := hashComp_constructible_scaling hα0 hα1 (hcf (enc a).length).1
      (hcf (enc a).length).2 hc (hℓ1 (enc a).length) (hℓle (enc a).length)
    have hrun := hashCompMachine_run_spec c dL ℓFn ΔFn (good a) (eval a) A (enc a) τ
      hc hdL (hℓ1 (enc a).length) (hℓle (enc a).length) (hΔ1 (enc a).length)
      (hA_good a) (hA_eval a) hsc.2.2.2.2.2.2.2.2.2.1 (hdens a)
    obtain ⟨T, hsGood, hT, hlenG, hprefG, hh, hpre, hout, hcat, hS, hOp, hQl⟩ := hrun
    have hq_le : (ℓFn (enc a).length + min (ℓFn (enc a).length) (ΔFn (enc a).length) - 1) /
        min (ℓFn (enc a).length) (ΔFn (enc a).length) ≤ dL * (Nat.log2 (enc a).length + 1) :=
      hsc.2.2.2.2.2.1.trans (hℓle (enc a).length)
    have ht_le : (c + 1) * ((ℓFn (enc a).length +
        min (ℓFn (enc a).length) (ΔFn (enc a).length) - 1) /
        min (ℓFn (enc a).length) (ΔFn (enc a).length)) ≤
        (c + 1) * dL * (Nat.log2 (enc a).length + 1) := by
      calc (c + 1) * _ ≤ (c + 1) * (dL * (Nat.log2 (enc a).length + 1)) :=
            Nat.mul_le_mul_left _ hq_le
        _ = (c + 1) * dL * (Nat.log2 (enc a).length + 1) := (Nat.mul_assoc ..).symm
    have hpb := hc_poly_bounds hq_le ht_le
      (by simpa [pCatBound, hcPCatBound] using hcB_le (enc a).length)
    have hev_eq : eval a hsGood = dec a := heval_sound a hsGood hlenG hprefG
    refine ⟨T, hT.trans hpb.1, hh, hpre, by rw [hout, hev_eq], hcat, hS,
      fun j hj op hop => ⟨(hOp j hj op hop).1, (hOp j hj op hop).2.trans hpb.2.2⟩,
      fun j hj hnone => ⟨(hQl j hj hnone).1.trans hpb.2.1,
        hc_qreader_mono (hQl j hj hnone).2 hpb.2.2⟩⟩
  have hfun' : CTISPFunWithOracle A dec enc encBool (fun n => pOut.eval n) Nat.log2
      (log2MinusAlpha α) :=
    CTISPFunWithOracle.of_affine_cat (a₁ := c1A) (a₂ := 0) (by simpa [cB] using hfun)
  exact ⟨pOut, dec, hfun', hdec⟩

/-- **Unconditional rational-`α ∈ [0, 1/2]` catalytic hash-compression compilation**. -/
theorem hashComp_mem_CTISPWithOracle_of_rat {β : Type} {enc : β ↪ List Bool}
    {L : Set β} (dec : β → Bool) (hdec : ∀ a, a ∈ L ↔ dec a = true)
    (α : ℚ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (c dL : ℕ) (hc : 2 ≤ c) (hdL : 1 ≤ dL)
    (ℓFn : ℕ → ℕ)
    (hℓ1 : ∀ n, 1 ≤ ℓFn n) (hℓle : ∀ n, ℓFn n ≤ dL * (Nat.log2 n + 1))
    (hℓS : ComputableInSpace ℓFn encNat encNat (fun n => (encNat n).length + 1))
    (good : β → List ℕ → ℕ → Bool) (eval : β → List ℕ → Bool)
    (A : Set (List Bool))
    (hA_good : ∀ a hs cand,
      hs.length < (ℓFn (enc a).length +
          min (ℓFn (enc a).length) (ratLogAlpha α.num.toNat α.den (enc a).length) - 1) /
        min (ℓFn (enc a).length) (ratLogAlpha α.num.toNat α.den (enc a).length) →
      (∀ h ∈ hs, h < 2 ^ (c * (Nat.log2 (enc a).length + 1))) →
      (hashCompQuery false (enc a)
        (min (ℓFn (enc a).length) (ratLogAlpha α.num.toNat α.den (enc a).length))
        (c * (Nat.log2 (enc a).length + 1)) hs cand ∈ A ↔ good a hs cand = true))
    (hA_eval : ∀ a hs,
      hs.length = (ℓFn (enc a).length +
          min (ℓFn (enc a).length) (ratLogAlpha α.num.toNat α.den (enc a).length) - 1) /
        min (ℓFn (enc a).length) (ratLogAlpha α.num.toNat α.den (enc a).length) →
      (∀ h ∈ hs, h < 2 ^ (c * (Nat.log2 (enc a).length + 1))) →
      (hashCompQuery true (enc a)
        (min (ℓFn (enc a).length) (ratLogAlpha α.num.toNat α.den (enc a).length))
        (c * (Nat.log2 (enc a).length + 1)) hs 0 ∈ A ↔ eval a hs = true))
    (heval_sound : ∀ a hs,
      hs.length = (ℓFn (enc a).length +
          min (ℓFn (enc a).length) (ratLogAlpha α.num.toNat α.den (enc a).length) - 1) /
        min (ℓFn (enc a).length) (ratLogAlpha α.num.toNat α.den (enc a).length) →
      IsGoodHashPrefix (good a) (c * (Nat.log2 (enc a).length + 1)) hs →
      eval a hs = dec a)
    (hdens : ∀ a hs,
      hs.length < (ℓFn (enc a).length +
          min (ℓFn (enc a).length) (ratLogAlpha α.num.toNat α.den (enc a).length) - 1) /
        min (ℓFn (enc a).length) (ratLogAlpha α.num.toNat α.den (enc a).length) →
      IsGoodHashPrefix (good a) (c * (Nat.log2 (enc a).length + 1)) hs →
      ((List.range (2 ^ (c * (Nat.log2 (enc a).length + 1)))).filter
        fun h => !good a hs h).length ≤
        2 ^ (c * (Nat.log2 (enc a).length + 1) - (Nat.log2 (enc a).length + 1))) :
    ∃ p : Polynomial ℕ,
      L ∈ CTISPWithOracle A enc (fun n => p.eval n) Nat.log2 (log2MinusAlpha (α : ℝ)) :=
  hashComp_mem_CTISPWithOracle_of_constructible dec hdec
    (by exact_mod_cast hα0)
    (by
      have hhalf : ((1 / 2 : ℚ) : ℝ) = (1 : ℝ) / 2 := by push_cast; rfl
      rw [← hhalf]; exact_mod_cast hα1)
    c dL hc hdL ℓFn (ratLogAlpha α.num.toNat α.den) hℓ1 hℓle hℓS
    (isConstructibleLogAlpha_of_rat hα0 hα1)
    good eval A hA_good hA_eval heval_sound hdens

/-- **Oracle elimination at `α = 0` into `CTISP[poly, log, log²]`** (used for `cor:nl` part 1 and
`circuit.tex` Corollary part 1). -/
theorem hashComp_elim_CTISP_log2_sq {β : Type} {enc : β ↪ List Bool}
    {L : Set β} (dec : β → Bool) (hdec : ∀ a, a ∈ L ↔ dec a = true)
    (c dL : ℕ) (hc : 2 ≤ c) (hdL : 1 ≤ dL)
    (ℓFn : ℕ → ℕ)
    (hℓ1 : ∀ n, 1 ≤ ℓFn n) (hℓle : ∀ n, ℓFn n ≤ dL * (Nat.log2 n + 1))
    (hℓS : ComputableInSpace ℓFn encNat encNat (fun n => (encNat n).length + 1))
    (good : β → List ℕ → ℕ → Bool) (eval : β → List ℕ → Bool)
    (A : Set (List Bool))
    (hA_good : ∀ a hs cand, hs.length < ℓFn (enc a).length →
      (∀ h ∈ hs, h < 2 ^ (c * (Nat.log2 (enc a).length + 1))) →
      (hashCompQuery false (enc a) 1 (c * (Nat.log2 (enc a).length + 1)) hs cand ∈ A ↔
        good a hs cand = true))
    (hA_eval : ∀ a hs, hs.length = ℓFn (enc a).length →
      (∀ h ∈ hs, h < 2 ^ (c * (Nat.log2 (enc a).length + 1))) →
      (hashCompQuery true (enc a) 1 (c * (Nat.log2 (enc a).length + 1)) hs 0 ∈ A ↔
        eval a hs = true))
    (heval_sound : ∀ a hs, hs.length = ℓFn (enc a).length →
      IsGoodHashPrefix (good a) (c * (Nat.log2 (enc a).length + 1)) hs →
      eval a hs = dec a)
    (hdens : ∀ a hs, hs.length < ℓFn (enc a).length →
      IsGoodHashPrefix (good a) (c * (Nat.log2 (enc a).length + 1)) hs →
      ((List.range (2 ^ (c * (Nat.log2 (enc a).length + 1)))).filter
        fun h => !good a hs h).length ≤
        2 ^ (c * (Nat.log2 (enc a).length + 1) - (Nat.log2 (enc a).length + 1)))
    (hA : ∃ ptIn : Polynomial ℕ,
      A ∈ CTISP encBits (fun n => ptIn.eval n) Nat.log2 (fun n => (Nat.log2 n + 1) ^ 2)) :
    ∃ p : Polynomial ℕ,
      L ∈ CTISP enc (fun n => p.eval n) Nat.log2 (fun n => (Nat.log2 n + 1) ^ 2) := by
  obtain ⟨hstepOp, hnext, hhalted, hqInit, hqAct, hqNext, hqHalt, hqOut⟩ :=
    hashCompMachine_parts_inSpace c hℓS isConstructibleLogAlpha_zero.inSpace
  let c1A := (c + 1) * c * (dL + 1)
  let pTime := hcPTime c dL
  let pQlen := hcPQlen c dL
  let pTq : Polynomial ℕ := Polynomial.C 1
  let pPos := hcPPos c dL
  let cS := 4000 * (c + 2) * (dL + 1) + 4000
  obtain ⟨pOut, hfun⟩ :=
    (hashCompMachine c ℓFn (fun _ => 1)).compile_elim_CTISPFun_log2_sq (α := β) (β := Bool)
      (enc := enc) (encOut := encBool) (A := A) (f := dec)
      hstepOp hnext hhalted hqInit hqAct hqNext hqHalt hqOut
      c1A 0 pTime pQlen pTq pPos cS (fun a => hcVirtualQuery (enc a)) (fun a τ => by
    have hmin1 : min (ℓFn (enc a).length) 1 = 1 := min_eq_right (hℓ1 (enc a).length)
    have hqeq : (ℓFn (enc a).length + min (ℓFn (enc a).length) 1 - 1) /
        min (ℓFn (enc a).length) 1 = ℓFn (enc a).length := by rw [hmin1]; omega
    have hcat : (c + 1) * ((ℓFn (enc a).length + min (ℓFn (enc a).length) 1 - 1) /
        min (ℓFn (enc a).length) 1) * (c * (Nat.log2 (enc a).length + 1)) ≤
        c1A * (Nat.log2 (enc a).length + 1) ^ 2 + 0 := by
      rw [hqeq]
      have h1 : (c + 1) * ℓFn (enc a).length ≤ (c + 1) * (dL * (Nat.log2 (enc a).length + 1)) :=
        Nat.mul_le_mul_left _ (hℓle (enc a).length)
      have h2 := Nat.mul_le_mul_right (c * (Nat.log2 (enc a).length + 1)) h1
      have h3 : (c + 1) * (dL * (Nat.log2 (enc a).length + 1)) *
          (c * (Nat.log2 (enc a).length + 1)) ≤
          c1A * (Nat.log2 (enc a).length + 1) ^ 2 + 0 := by
        have : (c + 1) * (dL * (Nat.log2 (enc a).length + 1)) *
            (c * (Nat.log2 (enc a).length + 1)) =
            (c + 1) * c * dL * (Nat.log2 (enc a).length + 1) ^ 2 := by ring
        rw [this, add_zero]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ dL))
      exact h2.trans h3
    have hqeq' : (ℓFn (enc a).length + 1 - 1) / 1 = ℓFn (enc a).length := by omega
    have hrun := hashCompMachine_run_spec c dL ℓFn (fun _ => 1) (good a) (eval a) A (enc a) τ
      hc hdL (hℓ1 (enc a).length) (hℓle (enc a).length) le_rfl
      (by simpa only [hmin1, hqeq'] using hA_good a)
      (by simpa only [hmin1, hqeq'] using hA_eval a) hcat
      (by simpa only [hmin1, hqeq'] using hdens a)
    obtain ⟨T, hsGood, hT, hlenG, hprefG, hh, hpre, hout, hcatR, hS, hOp, hQl⟩ := hrun
    have ht_le : (c + 1) * ((ℓFn (enc a).length + min (ℓFn (enc a).length) 1 - 1) /
        min (ℓFn (enc a).length) 1) ≤ (c + 1) * dL * (Nat.log2 (enc a).length + 1) := by
      rw [hqeq, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (hℓle (enc a).length)
    have hc1_le : c1A * (Nat.log2 (enc a).length + 1) ^ 2 + 0 ≤ c1A * ((enc a).length + 1) ^ 2 := by
      rw [add_zero]
      exact Nat.mul_le_mul_left c1A (Nat.pow_le_pow_left
        (by have := Nat.log2_le_self (enc a).length; omega) 2)
    have hpb := hc_poly_bounds (hqeq ▸ hℓle (enc a).length) ht_le hc1_le
    have hev_eq : eval a hsGood = dec a := heval_sound a hsGood (hqeq ▸ hlenG) hprefG
    refine ⟨T, hT.trans hpb.1, hh, hpre, by rw [hout, hev_eq], hcatR, hS,
      fun j hj op hop => ⟨(hOp j hj op hop).1, (hOp j hj op hop).2.trans hpb.2.2⟩,
      fun j hj hnone => ⟨(hQl j hj hnone).1.trans hpb.2.1,
        hc_qreader_mono (hQl j hj hnone).2 hpb.2.2⟩⟩) hA
  exact ⟨pOut, dec, hfun, hdec⟩

/-- **Oracle elimination at `α = 0` into `CSPACE[log, log²]`** (used for `cor:nl` part 2 and
`circuit.tex` Corollary part 2). -/
theorem hashComp_elim_CSPACE_log2_sq {β : Type} {enc : β ↪ List Bool}
    {L : Set β} (dec : β → Bool) (hdec : ∀ a, a ∈ L ↔ dec a = true)
    (c dL : ℕ) (hc : 2 ≤ c) (hdL : 1 ≤ dL)
    (ℓFn : ℕ → ℕ)
    (hℓ1 : ∀ n, 1 ≤ ℓFn n) (hℓle : ∀ n, ℓFn n ≤ dL * (Nat.log2 n + 1))
    (hℓS : ComputableInSpace ℓFn encNat encNat (fun n => (encNat n).length + 1))
    (good : β → List ℕ → ℕ → Bool) (eval : β → List ℕ → Bool)
    (A : Set (List Bool))
    (hA_good : ∀ a hs cand, hs.length < ℓFn (enc a).length →
      (∀ h ∈ hs, h < 2 ^ (c * (Nat.log2 (enc a).length + 1))) →
      (hashCompQuery false (enc a) 1 (c * (Nat.log2 (enc a).length + 1)) hs cand ∈ A ↔
        good a hs cand = true))
    (hA_eval : ∀ a hs, hs.length = ℓFn (enc a).length →
      (∀ h ∈ hs, h < 2 ^ (c * (Nat.log2 (enc a).length + 1))) →
      (hashCompQuery true (enc a) 1 (c * (Nat.log2 (enc a).length + 1)) hs 0 ∈ A ↔
        eval a hs = true))
    (heval_sound : ∀ a hs, hs.length = ℓFn (enc a).length →
      IsGoodHashPrefix (good a) (c * (Nat.log2 (enc a).length + 1)) hs →
      eval a hs = dec a)
    (hdens : ∀ a hs, hs.length < ℓFn (enc a).length →
      IsGoodHashPrefix (good a) (c * (Nat.log2 (enc a).length + 1)) hs →
      ((List.range (2 ^ (c * (Nat.log2 (enc a).length + 1)))).filter
        fun h => !good a hs h).length ≤
        2 ^ (c * (Nat.log2 (enc a).length + 1) - (Nat.log2 (enc a).length + 1)))
    (hA : A ∈ CSPACE encBits Nat.log2 (fun n => (Nat.log2 n + 1) ^ 2)) :
    L ∈ CSPACE enc Nat.log2 (fun n => (Nat.log2 n + 1) ^ 2) := by
  obtain ⟨hstepOp, hnext, hhalted, hqInit, hqAct, hqNext, hqHalt, hqOut⟩ :=
    hashCompMachine_parts_inSpace c hℓS isConstructibleLogAlpha_zero.inSpace
  let c1A := (c + 1) * c * (dL + 1)
  let pQlen := hcPQlen c dL
  let pTq : Polynomial ℕ := Polynomial.C 1
  let pPos := hcPPos c dL
  let cS := 4000 * (c + 2) * (dL + 1) + 4000
  have hfun :=
    (hashCompMachine c ℓFn (fun _ => 1)).compile_elim_CSPACEFun_log2_sq (α := β) (β := Bool)
      (enc := enc) (encOut := encBool) (A := A) (f := dec)
      hstepOp hnext hhalted hqInit hqAct hqNext hqHalt hqOut
      c1A 0 pQlen pTq pPos cS (fun a => hcVirtualQuery (enc a)) (fun a τ => by
    have hmin1 : min (ℓFn (enc a).length) 1 = 1 := min_eq_right (hℓ1 (enc a).length)
    have hqeq : (ℓFn (enc a).length + min (ℓFn (enc a).length) 1 - 1) /
        min (ℓFn (enc a).length) 1 = ℓFn (enc a).length := by rw [hmin1]; omega
    have hcat : (c + 1) * ((ℓFn (enc a).length + min (ℓFn (enc a).length) 1 - 1) /
        min (ℓFn (enc a).length) 1) * (c * (Nat.log2 (enc a).length + 1)) ≤
        c1A * (Nat.log2 (enc a).length + 1) ^ 2 + 0 := by
      rw [hqeq]
      have h1 : (c + 1) * ℓFn (enc a).length ≤ (c + 1) * (dL * (Nat.log2 (enc a).length + 1)) :=
        Nat.mul_le_mul_left _ (hℓle (enc a).length)
      have h2 := Nat.mul_le_mul_right (c * (Nat.log2 (enc a).length + 1)) h1
      have h3 : (c + 1) * (dL * (Nat.log2 (enc a).length + 1)) *
          (c * (Nat.log2 (enc a).length + 1)) ≤
          c1A * (Nat.log2 (enc a).length + 1) ^ 2 + 0 := by
        have : (c + 1) * (dL * (Nat.log2 (enc a).length + 1)) *
            (c * (Nat.log2 (enc a).length + 1)) =
            (c + 1) * c * dL * (Nat.log2 (enc a).length + 1) ^ 2 := by ring
        rw [this, add_zero]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ dL))
      exact h2.trans h3
    have hqeq' : (ℓFn (enc a).length + 1 - 1) / 1 = ℓFn (enc a).length := by omega
    have hrun := hashCompMachine_run_spec c dL ℓFn (fun _ => 1) (good a) (eval a) A (enc a) τ
      hc hdL (hℓ1 (enc a).length) (hℓle (enc a).length) le_rfl
      (by simpa only [hmin1, hqeq'] using hA_good a)
      (by simpa only [hmin1, hqeq'] using hA_eval a) hcat
      (by simpa only [hmin1, hqeq'] using hdens a)
    obtain ⟨T, hsGood, _, hlenG, hprefG, hh, hpre, hout, hcatR, hS, hOp, hQl⟩ := hrun
    have ht_le : (c + 1) * ((ℓFn (enc a).length + min (ℓFn (enc a).length) 1 - 1) /
        min (ℓFn (enc a).length) 1) ≤ (c + 1) * dL * (Nat.log2 (enc a).length + 1) := by
      rw [hqeq, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (hℓle (enc a).length)
    have hc1_le : c1A * (Nat.log2 (enc a).length + 1) ^ 2 + 0 ≤ c1A * ((enc a).length + 1) ^ 2 := by
      rw [add_zero]
      exact Nat.mul_le_mul_left c1A (Nat.pow_le_pow_left
        (by have := Nat.log2_le_self (enc a).length; omega) 2)
    have hpb := hc_poly_bounds (hqeq ▸ hℓle (enc a).length) ht_le hc1_le
    have hev_eq : eval a hsGood = dec a := heval_sound a hsGood (hqeq ▸ hlenG) hprefG
    refine ⟨T, hh, hpre, by rw [hout, hev_eq], hcatR, hS,
      fun j hj op hop => ⟨(hOp j hj op hop).1, (hOp j hj op hop).2.trans hpb.2.2⟩,
      fun j hj hnone => ⟨(hQl j hj hnone).1.trans hpb.2.1,
        hc_qreader_mono (hQl j hj hnone).2 hpb.2.2⟩⟩) hA
  exact ⟨dec, hfun, hdec⟩

end

end Papers.arxiv_2512_09374
