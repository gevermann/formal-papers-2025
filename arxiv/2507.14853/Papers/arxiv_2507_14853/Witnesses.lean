module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khoa Nguyen, Tanveer Khan, Hossein
   Abdinasibfar, Antonis Michalas, "A Privacy-Centric Approach: Scalable and Secure Federated
   Learning Enabled by Hybrid Homomorphic Encryption", arXiv:2507.14853,
   https://arxiv.org/abs/2507.14853. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14853.FLHHE
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Intended-Domain Witnesses

Unconditional non-degenerate witnesses inhabiting every custom structure and headline theorem
introduced for `arXiv:2507.14853`:

- A concrete 4-dimensional linear-homomorphic `HHEScheme` over `Fin 4 → ℝ` with nontrivial scaling
  key `3 : ℝˣ`, nontrivial symmetric mask `(1, 2, 3, 4)`, homomorphic transciphering `Decomp`,
  and exact `SimpAvg` evaluation across `K = 3` clients.
- A concrete Rubato / RtF quantization and transciphering witness with prime modulus `q = 257`,
  scaling factor `Δ = 16`, vector dimension `d = 4`, and `K = 3` clients in `[-1, 1]^4`,
  achieving coordinatewise aggregation error `≤ 1 / 32` and perfect secrecy under uniform
  keystreams.
- Concrete `K = 3`, `d = 4` infinite-fiber client-view privacy witness.
- Concrete communication profiles reproducing the measured per-round and multi-round MB totals
  of §6 (`main.tex:360, 492-494, 566-571`).

## Main definitions

* `Papers.arxiv_2507_14853.demoHEScheme`, `Papers.arxiv_2507_14853.demoSKEScheme`,
  `Papers.arxiv_2507_14853.demoHHEScheme`: concrete 4D linear-homomorphic HHE witness.
* `Papers.arxiv_2507_14853.demoWeights`: `K = 3`, `d = 4` client weight vectors in `[-1, 1]`.
* `Papers.arxiv_2507_14853.plainCommProfile`, `Papers.arxiv_2507_14853.heCommProfile`,
  `Papers.arxiv_2507_14853.hheCommProfile`: communication profiles from Table 4 (`main.tex:492`).

## Main results

* `Papers.arxiv_2507_14853.witness_flhhe_exact_eq_simpAvg`: unconditional non-vacuity witness
  jointly inhabiting `HEScheme.Correct`, `SKEScheme.Correct`, `HHEScheme.DecompCorrect`, and
  `flhhe_exact_eq_simpAvg` on `K = 3`, `d = 4`.
* `Papers.arxiv_2507_14853.witness_rubato_flhhe_error`: unconditional Rubato-`FLHHE`
  transciphering + `SimpAvg` error witness (`q = 257`, `Δ = 16`, `K = 3`, `d = 4`).
* `Papers.arxiv_2507_14853.witness_clientView_three_clients_infinite`: unconditional `K = 3`,
  `d = 4` infinite privacy fiber witness.
* `Papers.arxiv_2507_14853.witness_commCost_table4`: Table 4 communication cost identities and
  strict `FLHHE < HE` scaling witness.
-/

public section

namespace Papers.arxiv_2507_14853

open Cslib
open scoped NNReal

/-! ### Concrete 4D Linear-Homomorphic HHE Witness (`K = 3`, `d = 4`) -/

/-- Nonzero scalar key `3 : ℝˣ` used in the concrete linear-homomorphic witness. -/
noncomputable def demoKeyUnit : ℝˣ := Units.mk0 (3 : ℝ) (by norm_num)

/-- Nonzero 4-dimensional symmetric key vector `(1, 2, 3, 4)`. -/
def demoSymKey : Fin 4 → ℝ := fun j ↦ (j.val + 1 : ℝ)

/-- Concrete 4-dimensional `HEScheme` over `Fin 4 → ℝ` supporting homomorphic `SimpAvg`
evaluation via multiplicative key masking `x ↦ sk • x`. -/
noncomputable def demoHEScheme :
    HEScheme ℝˣ ℝˣ ℝˣ (Fin 4 → ℝ) (Fin 4 → ℝ) Unit where
  keyGen _ := pure (demoKeyUnit, demoKeyUnit, demoKeyUnit)
  encrypt _ pk x := pure (fun j ↦ (pk : ℝ) * x j)
  eval _ _ _ cs := pure (simpAvgList cs)
  decrypt _ sk c := fun j ↦ (sk : ℝ)⁻¹ * c j
  evalPlain _ xs := simpAvgList xs
  permitted _ _ arity := 0 < arity

/-- Concrete 4-dimensional additive `SKEScheme` masking vectors by `demoSymKey`. -/
def demoSKEScheme : SKEScheme (Fin 4 → ℝ) (Fin 4 → ℝ) (Fin 4 → ℝ) where
  keyGen _ := pure demoSymKey
  encrypt _ k x := pure (fun j ↦ x j + k j)
  decrypt _ k c := fun j ↦ c j - k j

/-- Concrete 4-dimensional `HHEScheme` combining `demoHEScheme` and `demoSKEScheme` via
homomorphic unmasking `Decomp(evk, c, c_K) = evk • c - c_K`. -/
noncomputable def demoHHEScheme :
    HHEScheme ℝˣ ℝˣ ℝˣ (Fin 4 → ℝ) (Fin 4 → ℝ) (Fin 4 → ℝ) (Fin 4 → ℝ) (Fin 4 → ℝ) Unit where
  he := demoHEScheme
  ske := demoSKEScheme
  encKey _ pk k := pure (fun j ↦ (pk : ℝ) * k j)
  decomp _ evk c cK := pure (fun j ↦ (evk : ℝ) * c j - cK j)

private theorem list_map_eq_of_forall₂ {α β : Type*} (f : β → α) :
    ∀ {xs : List α} {ys : List β},
      List.Forall₂ (fun x y ↦ f y = x) xs ys → ys.map f = xs
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hr => by
      simp only [List.map_cons, h, list_map_eq_of_forall₂ f hr]

/-- `demoHEScheme` satisfies `HEScheme.Correct`. -/
theorem demoHEScheme_correct : demoHEScheme.Correct where
  decrypt_encrypt n pk evk sk hkey x c hc := by
    simp only [demoHEScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkey hc
    rcases hkey with ⟨rfl, rfl, rfl⟩
    subst hc
    ext j
    simp only [demoHEScheme]
    have hne : (demoKeyUnit : ℝ) ≠ 0 := demoKeyUnit.ne_zero
    field_simp [hne]
  decrypt_eval n pk evk sk hkey f xs cs _ hvalid c hc := by
    simp only [demoHEScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkey hc
    rcases hkey with ⟨rfl, rfl, rfl⟩
    subst hc
    have hrel : List.Forall₂ (fun (x ct : Fin 4 → ℝ) ↦
        (fun j ↦ (demoKeyUnit : ℝ)⁻¹ * ct j) = x) xs cs := by
      simpa only [demoHEScheme] using demoHEScheme.validCiphertexts_iff.mp hvalid
    have hmap : cs.map (fun (ct : Fin 4 → ℝ) j ↦ (demoKeyUnit : ℝ)⁻¹ * ct j) = xs :=
      list_map_eq_of_forall₂ (fun (ct : Fin 4 → ℝ) j ↦ (demoKeyUnit : ℝ)⁻¹ * ct j) hrel
    change (fun j ↦ (demoKeyUnit : ℝ)⁻¹ * simpAvgList cs j) = simpAvgList xs
    rw [simpAvgList_scale, hmap]

/-- `demoSKEScheme` satisfies `SKEScheme.Correct`. -/
theorem demoSKEScheme_correct : demoSKEScheme.Correct where
  decrypt_encrypt n k _ x c hc := by
    simp only [demoSKEScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
    subst hc
    ext j
    simp only [demoSKEScheme, add_sub_cancel_right]

/-- `demoHHEScheme` satisfies `HHEScheme.DecompCorrect`. -/
theorem demoHHEScheme_decompCorrect : demoHHEScheme.DecompCorrect where
  decrypt_decomp n pk evk sk hkey k hk cK hcK x c hc c' hc' := by
    rw [demoHHEScheme.keyGen_eq] at hkey
    rw [demoHHEScheme.decrypt_eq]
    simp only [demoHHEScheme, demoHEScheme, demoSKEScheme, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hkey hk hcK hc hc'
    rcases hkey with ⟨rfl, rfl, rfl⟩
    subst hk hcK hc hc'
    ext j
    simp only [demoHHEScheme, demoHEScheme, demoSKEScheme]
    have hne : (demoKeyUnit : ℝ) ≠ 0 := demoKeyUnit.ne_zero
    field_simp [hne]

/-- Three distinct non-zero 4-dimensional client weight vectors in `[-1, 1]^4` (`main.tex:287`). -/
noncomputable def demoWeights : Fin 3 → Fin 4 → ℝ
  | ⟨0, _⟩ => ![1 / 2, -1 / 4, 3 / 4, -1 / 2]
  | ⟨1, _⟩ => ![-1 / 4, 3 / 4, -1 / 2, 1 / 2]
  | ⟨2, _⟩ => ![1 / 4, -1 / 2, 1 / 4, 0]

/-- Every entry of `demoWeights` lies in `[-1, 1]`. -/
theorem demoWeights_abs_le_one (k : Fin 3) (j : Fin 4) : |demoWeights k j| ≤ 1 := by
  fin_cases k <;> fin_cases j <;> simp [demoWeights] <;> norm_num

/-- **Unconditional joint non-vacuity witness for `flhhe_exact_eq_simpAvg`**:
jointly inhabits `HEScheme.Correct`, `SKEScheme.Correct`, `HHEScheme.DecompCorrect`, and all
execution-support hypotheses on `demoHHEScheme` with `K = 3` clients and `d = 4` weights. -/
theorem witness_flhhe_exact_eq_simpAvg :
    ∃ (pk evk sk : ℝˣ) (pairs : List ((Fin 4 → ℝ) × (Fin 4 → ℝ)))
      (cs' : List (Fin 4 → ℝ)) (cEval : Fin 4 → ℝ),
      (pk, evk, sk) ∈ (ProbComp.eval (demoHHEScheme.keyGen 128)).support ∧
      pairs ∈ (ProbComp.eval (demoHHEScheme.encryptMany 128 pk (List.ofFn demoWeights))).support ∧
      cs' ∈ (ProbComp.eval (demoHHEScheme.decompMany 128 evk pairs)).support ∧
      cEval ∈ (ProbComp.eval (demoHHEScheme.eval 128 evk () cs')).support ∧
      demoHHEScheme.decrypt 128 sk cEval = simpAvg demoWeights := by
  have hkey : (demoKeyUnit, demoKeyUnit, demoKeyUnit) ∈
      (ProbComp.eval (demoHHEScheme.keyGen 128)).support := by
    rw [demoHHEScheme.keyGen_eq]
    simp [demoHHEScheme, demoHEScheme]
  obtain ⟨pairs, hpairs⟩ :=
    (ProbComp.eval (demoHHEScheme.encryptMany 128 demoKeyUnit (List.ofFn demoWeights)))
      |>.support_nonempty
  obtain ⟨cs', hcs'⟩ :=
    (ProbComp.eval (demoHHEScheme.decompMany 128 demoKeyUnit pairs)).support_nonempty
  obtain ⟨cEval, hcEval⟩ :=
    (ProbComp.eval (demoHHEScheme.eval 128 demoKeyUnit () cs')).support_nonempty
  refine ⟨demoKeyUnit, demoKeyUnit, demoKeyUnit, pairs, cs', cEval,
    hkey, hpairs, hcs', hcEval, ?_⟩
  have hperm : demoHHEScheme.he.permitted 128 () 3 := by
    simp [demoHHEScheme, demoHEScheme]
  exact flhhe_exact_eq_simpAvg demoHEScheme_correct demoSKEScheme_correct
    demoHHEScheme_decompCorrect (fun _ ↦ rfl) hkey hperm demoWeights hpairs hcs' hcEval

/-! ### Concrete Rubato / `FLHHE` Witness (`q = 257`, `Δ = 16`, `K = 3`, `d = 4`) -/

/-- Nonzero deterministic keystream vectors in `ℤ_257^4` for three clients. -/
def demoKeystreams : Fin 3 → Fin 4 → ZMod 257 :=
  fun k j ↦ ((17 * (k.val + 1) + 23 * (j.val + 1) : ℕ) : ZMod 257)

/-- **Unconditional Rubato-`FLHHE` end-to-end transciphering witness**:
with prime modulus `q = 257`, scale `Δ = 16`, `K = 3` clients, and `d = 4` weights in `[-1, 1]^4`,
homomorphic keystream subtraction, centered lifting, dequantization, and `SimpAvg` recover the
plaintext average within `1 / 32` per coordinate, while ideal uniform keystreams over `ℤ_257^4`
are perfectly secret. -/
theorem witness_rubato_flhhe_error :
    (∀ j : Fin 4,
      |simpAvg (fun k ↦ dequantize 16
          (centeredLiftVec 257
            (AddMonoidHom.id (Fin 4 → ZMod 257)
              (rubatoSymEnc (demoKeystreams k) (quantizeMod 257 16 (demoWeights k)) -
                demoKeystreams k)))) j -
        simpAvg demoWeights j| ≤ 1 / 32) ∧
    (rubatoIdealCipher 4 257).PerfectlySecret := by
  refine ⟨fun j ↦ ?_, rubatoIdealCipher_perfectlySecret 4 257⟩
  have h := rubato_flhhe_exact_transcipher_error_le (K := 3) (d := 4) (q := 257)
    (by omega) (AddMonoidHom.id (Fin 4 → ZMod 257)) (Δ := 16) (B := 1)
    (by norm_num) demoWeights demoWeights_abs_le_one (by norm_num)
    (z := demoKeystreams)
    (ctC := fun k ↦ rubatoSymEnc (demoKeystreams k) (quantizeMod 257 16 (demoWeights k)))
    (ctZ := demoKeystreams)
    (fun _ ↦ rfl) (fun _ ↦ rfl) j
  norm_num at h
  exact h

/-- **Unconditional `K = 3`, `d = 4` client-view privacy witness**:
client `0` observing its own model `demoWeights 0` and `simpAvg demoWeights` faces an infinite
family of consistent peer weight profiles. -/
theorem witness_clientView_three_clients_infinite :
    Set.Infinite
      {w' : Fin 3 → Fin 4 → ℝ | w' 0 = demoWeights 0 ∧ simpAvg w' = simpAvg demoWeights} :=
  clientView_three_or_more_infinite (by omega) (by omega) 0 demoWeights

/-! ### Concrete Communication Profiles from Table 4 (`main.tex:360, 492-494`) -/

/-- Plaintext per-client, per-round communication profile (`0.563` MB send, `0.564` MB receive;
Table 4, `main.tex:492`). -/
noncomputable def plainCommProfile : CommProfile :=
  ⟨(563 : ℝ≥0) / 1000, (564 : ℝ≥0) / 1000⟩

/-- Pure CKKS HE per-client, per-round communication profile (`16.8` MB send, `16.8` MB receive;
Table 4, `main.tex:493`). -/
noncomputable def heCommProfile : CommProfile :=
  ⟨(168 : ℝ≥0) / 10, (168 : ℝ≥0) / 10⟩

/-- `FLHHE` per-client, per-round communication profile (`1.048` MB send, `16.8` MB receive;
Table 4, `main.tex:494`). -/
noncomputable def hheCommProfile : CommProfile :=
  ⟨(1048 : ℝ≥0) / 1000, (168 : ℝ≥0) / 10⟩

/-- **Concrete Table 4 and Figure 2 communication-cost verification**
(`main.tex:360, 492-494, 571`): verifies per-round totals (`1.127`, `33.6`, `17.848` MB), the
3-client single-round `FLHHE` total (`53.544` MB), strict multi-round savings `FLHHE < HE` for
`3` clients over `10` rounds, and the ratio bounds `1 / 2 < 17.848 / 33.6 < 1`. -/
theorem witness_commCost_table4 :
    plainCommProfile.roundCost = (1127 : ℝ≥0) / 1000 ∧
    heCommProfile.roundCost = (336 : ℝ≥0) / 10 ∧
    hheCommProfile.roundCost = (17848 : ℝ≥0) / 1000 ∧
    totalCommCost hheCommProfile 3 1 = (53544 : ℝ≥0) / 1000 ∧
    totalCommCost hheCommProfile 3 10 < totalCommCost heCommProfile 3 10 ∧
    (1 / 2 : ℝ) < (hheCommProfile.roundCost : ℝ) / (heCommProfile.roundCost : ℝ) ∧
    (hheCommProfile.roundCost : ℝ) / (heCommProfile.roundCost : ℝ) < 1 := by
  have h1 : plainCommProfile.roundCost = (1127 : ℝ≥0) / 1000 := by
    apply NNReal.eq
    simp only [plainCommProfile, CommProfile.roundCost_mk, NNReal.coe_add, NNReal.coe_div,
      NNReal.coe_ofNat]
    norm_num
  have h2 : heCommProfile.roundCost = (336 : ℝ≥0) / 10 := by
    apply NNReal.eq
    simp only [heCommProfile, CommProfile.roundCost_mk, NNReal.coe_add, NNReal.coe_div,
      NNReal.coe_ofNat]
    norm_num
  have h3 : hheCommProfile.roundCost = (17848 : ℝ≥0) / 1000 := by
    apply NNReal.eq
    simp only [hheCommProfile, CommProfile.roundCost_mk, NNReal.coe_add, NNReal.coe_div,
      NNReal.coe_ofNat]
    norm_num
  have h4 : totalCommCost hheCommProfile 3 1 = (53544 : ℝ≥0) / 1000 := by
    apply NNReal.eq
    simp only [hheCommProfile, totalCommCost_mk, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_add, NNReal.coe_div, NNReal.coe_ofNat]
    norm_num
  have hup : hheCommProfile.upload < heCommProfile.upload := by
    rw [← NNReal.coe_lt_coe]
    simp only [hheCommProfile, heCommProfile, NNReal.coe_div, NNReal.coe_ofNat]
    norm_num
  have hupPos : 0 < hheCommProfile.upload := by
    rw [← NNReal.coe_pos]
    simp only [hheCommProfile, NNReal.coe_div, NNReal.coe_ofNat]
    norm_num
  have hlt := totalCommCost_lt_of_upload_lt hup rfl (clients := 3) (rounds := 10)
    (by omega) (by omega)
  have hratio := commCost_hhe_over_he_ratio_bounds (pHHE := hheCommProfile) (pHE := heCommProfile)
    rfl rfl hupPos hup
  exact ⟨h1, h2, h3, h4, hlt, hratio.1, hratio.2.1⟩

end Papers.arxiv_2507_14853
