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

public import Papers.arxiv_2507_14853.HHE
public import Papers.arxiv_2507_14853.Rubato
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Set.Finite.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FLHHE Federated Learning Aggregation, Accuracy, Privacy, and Scaling

Formalization of the `FLHHE` protocol (§4–§6, `main.tex:212-571`) from Nguyen, Khan,
Abdinasibfar, and Michalas, *"A Privacy-Centric Approach: Scalable and Secure Federated Learning
Enabled by Hybrid Homomorphic Encryption"* (`arXiv:2507.14853`):

- Simple federated weight averaging `SimpAvg`: `w_global = (1 / K) * ∑ k, w_k` (§5, `main.tex:250`).
- Exact functional equivalence under exact HHE and `K`-independent quantization/approximation error
  bounds under Rubato/CKKS HHE (§3.4, §5, §6.1).
- Semi-honest threat model analysis (§4.2, `main.tex:229-237`):
  - Client-view sharpness (Requirement (i)): exact recovery for `K = 2` vs. infinite
    non-identifiable affine fiber of consistent peer profiles for `K ≥ 3`.
  - Multi-client, multi-round server privacy (Requirements (ii)–(iii)) via `WordLoRINDCPA`.
- Per-client and multi-round communication cost scaling (§6, `main.tex:360, 481-571`), including
  the analytical factor-of-2 total-cost bound when server downloads remain HE-encrypted.

## Main definitions

* `Papers.arxiv_2507_14853.simpAvg`: simple unweighted federated average across `K` clients.
* `Papers.arxiv_2507_14853.simpAvgList`: list-valued simple average for `HHEScheme.evalPlain`.
* `Papers.arxiv_2507_14853.quantizedSimpAvg`: `SimpAvg` applied to Rubato-quantized client
  models.
* `Papers.arxiv_2507_14853.CommProfile`, `Papers.arxiv_2507_14853.totalCommCost`: per-client
  upload/download profile and `K`-client, `R`-round total communication cost.

## Main results

* `Papers.arxiv_2507_14853.simpAvg_abs_le`: range preservation (`[-B, B]` invariance, e.g.
  `[-1, 1]` as in `main.tex:287`).
* `Papers.arxiv_2507_14853.quantizedSimpAvg_error_le`: `K`-independent quantization error bound
  `≤ 1 / (2 * Δ)`.
* `Papers.arxiv_2507_14853.approxFLHHE_error_le`: `K`-independent combined quantization plus HE
  approximation error bound `≤ 1 / (2 * Δ) + ε`.
* `Papers.arxiv_2507_14853.rubato_flhhe_exact_transcipher_error_le`: end-to-end Rubato
  homomorphic transciphering + `SimpAvg` accuracy bound `≤ 1 / (2 * Δ)`.
* `Papers.arxiv_2507_14853.flhhe_exact_eq_simpAvg`: exact equality of decrypted HHE-evaluated
  `SimpAvg` and plaintext `SimpAvg`.
* `Papers.arxiv_2507_14853.clientView_two_clients_recovery` and
  `Papers.arxiv_2507_14853.clientView_three_or_more_infinite`: sharp privacy threshold between
  `K = 2` and `K ≥ 3` clients under `SimpAvg`.
* `Papers.arxiv_2507_14853.flhhe_server_privacy_wordLoRINDCPA`: `K(λ) * R(λ)`-upload
  computational `WordLoRINDCPA` privacy against a semi-honest aggregation server.
* `Papers.arxiv_2507_14853.commCost_hhe_over_he_ratio_bounds`: exact ratio bounds
  `1 / 2 < (u_HHE + d) / (d + d) < 1` explaining the asymptotic factor-of-2 communication ceiling.
-/

public section

namespace Papers.arxiv_2507_14853

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Encryption
open Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-! ### `SimpAvg` Aggregation and Stability (§5, `main.tex:250`) -/

/-- Simple federated weight averaging `SimpAvg`: `w_global = (1 / K) * ∑_{k=1}^K w_k`
(§5, `main.tex:250`). Callers guard `0 < K` to avoid Lean's totalized `1 / 0 = 0`. -/
noncomputable def simpAvg {K d : ℕ} (w : Fin K → Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ (1 / (K : ℝ)) * ∑ k : Fin K, w k j

/-- List-input counterpart of `simpAvg` matching `HEScheme.evalPlain : Fn → List Msg → Msg`. -/
noncomputable def simpAvgList {d : ℕ} (ws : List (Fin d → ℝ)) : Fin d → ℝ :=
  fun j ↦ (1 / (ws.length : ℝ)) * (ws.map (fun v ↦ v j)).sum

private theorem list_sum_map_mul {α : Type*} (s : ℝ) (f : α → ℝ) :
    ∀ xs : List α, (xs.map (fun a ↦ s * f a)).sum = s * (xs.map f).sum
  | [] => by simp
  | a :: xs => by
      simp only [List.map_cons, List.sum_cons, list_sum_map_mul s f xs, mul_add]

/-- Scalar linearity of `simpAvgList`: scaling the average equals averaging the scaled vectors. -/
theorem simpAvgList_scale {d : ℕ} (s : ℝ) (ws : List (Fin d → ℝ)) :
    (fun j ↦ s * simpAvgList ws j) = simpAvgList (ws.map (fun v j ↦ s * v j)) := by
  ext j
  simp only [simpAvgList, List.length_map, List.map_map, Function.comp_def]
  rw [← mul_left_comm, ← list_sum_map_mul]

/-- On `List.ofFn w`, `simpAvgList` agrees identically with `simpAvg w`. -/
theorem simpAvgList_ofFn {K d : ℕ} (w : Fin K → Fin d → ℝ) :
    simpAvgList (List.ofFn w) = simpAvg w := by
  ext j
  simp only [simpAvgList, simpAvg, List.length_ofFn, List.map_ofFn, Function.comp_def,
    List.sum_ofFn]

/-- Averaging identical client models returns that model whenever `0 < K`. -/
theorem simpAvg_const {K d : ℕ} (hK : 0 < K) (w₀ : Fin d → ℝ) :
    simpAvg (fun _ : Fin K ↦ w₀) = w₀ := by
  ext j
  have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simp only [simpAvg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hKR]

/-- `SimpAvg` is invariant under arbitrary permutations of the `K` clients. -/
theorem simpAvg_perm {K d : ℕ} (w : Fin K → Fin d → ℝ) (σ : Equiv.Perm (Fin K)) :
    simpAvg (fun k ↦ w (σ k)) = simpAvg w := by
  ext j
  simp only [simpAvg]
  congr 1
  exact Equiv.sum_comp σ (fun k ↦ w k j)

/-- **Range preservation of `SimpAvg`**: if every client's weights lie in `[-B, B]` (for example
`B = 1` as in §6, `main.tex:287`), then the aggregated global model also lies in `[-B, B]`. -/
theorem simpAvg_abs_le {K d : ℕ} (hK : 0 < K) {w : Fin K → Fin d → ℝ} {B : ℝ}
    (hw : ∀ k j, |w k j| ≤ B) (j : Fin d) :
    |simpAvg w j| ≤ B := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  simp only [simpAvg, abs_mul, abs_of_pos (one_div_pos.mpr hKpos)]
  calc
    (1 / (K : ℝ)) * |∑ k : Fin K, w k j|
      ≤ (1 / (K : ℝ)) * ∑ k : Fin K, |w k j| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / (K : ℝ)) * ∑ _k : Fin K, B := by
          gcongr with k
          exact hw k j
    _ = B := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hKpos.ne']

/-- **`K`-independent `ℓ_∞` stability of `SimpAvg`**: if two sets of `K` client models differ by at
most `ε` in every coordinate, their `SimpAvg` aggregates also differ by at most `ε`. -/
theorem simpAvg_sub_abs_le {K d : ℕ} (hK : 0 < K) {w₁ w₂ : Fin K → Fin d → ℝ} {ε : ℝ}
    (hdiff : ∀ k j, |w₁ k j - w₂ k j| ≤ ε) (j : Fin d) :
    |simpAvg w₁ j - simpAvg w₂ j| ≤ ε := by
  have hrew : simpAvg w₁ j - simpAvg w₂ j = simpAvg (fun k i ↦ w₁ k i - w₂ k i) j := by
    simp only [simpAvg, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [hrew]
  exact simpAvg_abs_le hK hdiff j

/-! ### Exact and Approximate HHE–Plaintext `SimpAvg` Equivalence (§3.4, §5, §6.1) -/

/-- Plaintext `SimpAvg` applied to Rubato-quantized and dequantized client models. -/
noncomputable def quantizedSimpAvg {K d : ℕ} (Δ : ℝ) (w : Fin K → Fin d → ℝ) : Fin d → ℝ :=
  simpAvg (fun k ↦ dequantize Δ (quantizeInt Δ (w k)))

/-- **`K`-independent quantization error bound for `SimpAvg`**: quantizing each client's weight
vector with scale `Δ > 0` before averaging alters the global model by at most `1 / (2 * Δ)` per
coordinate, independent of the number of clients `K`. -/
theorem quantizedSimpAvg_error_le {K d : ℕ} (hK : 0 < K) {Δ : ℝ} (hΔ : 0 < Δ)
    (w : Fin K → Fin d → ℝ) (j : Fin d) :
    |quantizedSimpAvg Δ w j - simpAvg w j| ≤ 1 / (2 * Δ) :=
  simpAvg_sub_abs_le hK (fun k i ↦ quantize_dequantize_error_le hΔ (w k) i) j

/-- **Approximate CKKS/Rubato `FLHHE` accuracy bound**: if homomorphic transciphering and CKKS
averaging introduce at most `ε` additional coordinatewise noise relative to `quantizedSimpAvg`,
then the decrypted `FLHHE` global model is within `1 / (2 * Δ) + ε` of exact plaintext `SimpAvg`,
independent of the number of clients `K`. -/
theorem approxFLHHE_error_le {K d : ℕ} (hK : 0 < K) {Δ ε : ℝ} (hΔ : 0 < Δ)
    (w : Fin K → Fin d → ℝ) (wHHE : Fin d → ℝ)
    (hnoise : ∀ j, |wHHE j - quantizedSimpAvg Δ w j| ≤ ε) (j : Fin d) :
    |wHHE j - simpAvg w j| ≤ 1 / (2 * Δ) + ε := by
  have h1 := hnoise j
  have h2 := quantizedSimpAvg_error_le hK hΔ w j
  have htri : |wHHE j - simpAvg w j| ≤
      |wHHE j - quantizedSimpAvg Δ w j| + |quantizedSimpAvg Δ w j - simpAvg w j| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le (wHHE j - quantizedSimpAvg Δ w j) (quantizedSimpAvg Δ w j - simpAvg w j)
  linarith

/-- **End-to-end Rubato-`FLHHE` transciphering and aggregation error bound**:
for `K > 0` clients whose weights satisfy `|w k j| ≤ B` with `0 < Δ` and `2 * Δ * B + 1 < q`,
if the server homomorphically subtracts each client's evaluated keystream `ctZ k` from its scaled
symmetric ciphertext `ctC k` under an additive FV decryption map `decFV`, then centered-lifted
dequantization and `SimpAvg` recover plaintext `simpAvg w` within `1 / (2 * Δ)` per coordinate. -/
theorem rubato_flhhe_exact_transcipher_error_le {K d q : ℕ} [NeZero q] {Ct : Type*} [AddGroup Ct]
    (hK : 0 < K) (decFV : Ct →+ (Fin d → ZMod q)) {Δ B : ℝ}
    (hΔ : 0 < Δ) (w : Fin K → Fin d → ℝ) (hw : ∀ k j, |w k j| ≤ B)
    (hmod : 2 * Δ * B + 1 < (q : ℝ))
    {z : Fin K → Fin d → ZMod q} {ctC ctZ : Fin K → Ct}
    (hC : ∀ k, decFV (ctC k) = rubatoSymEnc (z k) (quantizeMod q Δ (w k)))
    (hZ : ∀ k, decFV (ctZ k) = z k) (j : Fin d) :
    |simpAvg (fun k ↦ dequantize Δ (centeredLiftVec q (decFV (ctC k - ctZ k)))) j -
        simpAvg w j| ≤ 1 / (2 * Δ) :=
  simpAvg_sub_abs_le hK (fun k i ↦
    rubato_end_to_end_error_le decFV hΔ (w k) (hw k) hmod (hC k) (hZ k) i) j

/-- **Exact HHE–plaintext `SimpAvg` equivalence** (§5, `main.tex:248-252`):
whenever an `HHEScheme` over `Fin d → ℝ` is correct (`he.Correct`, `ske.Correct`, `DecompCorrect`)
and permits an aggregation function `avgFn` whose plaintext semantics is `simpAvgList`, decrypting
the `FLHHE` server's homomorphic aggregation of `K` clients' transciphered models recovers the
plaintext `simpAvg w` identically. -/
theorem flhhe_exact_eq_simpAvg.{u} {PK EVK SK Ct Fn : Type} {Key KeyCt SymCt : Type u}
    {K d : ℕ} {H : HHEScheme PK EVK SK Key KeyCt (Fin d → ℝ) SymCt Ct Fn}
    (hhe : H.he.Correct) (hske : H.ske.Correct) (hdecomp : H.DecompCorrect)
    {avgFn : Fn} (havg : ∀ ws, H.he.evalPlain avgFn ws = simpAvgList ws)
    {n : ℕ} {pk : PK} {evk : EVK} {sk : SK}
    (hkey : (pk, evk, sk) ∈ (ProbComp.eval (H.keyGen n)).support)
    (hperm : H.he.permitted n avgFn K)
    (w : Fin K → Fin d → ℝ)
    {pairs : List (KeyCt × SymCt)}
    (hpairs : pairs ∈ (ProbComp.eval (H.encryptMany n pk (List.ofFn w))).support)
    {cs' : List Ct}
    (hcs' : cs' ∈ (ProbComp.eval (H.decompMany n evk pairs)).support)
    {cEval : Ct}
    (hcEval : cEval ∈ (ProbComp.eval (H.eval n evk avgFn cs')).support) :
    H.decrypt n sk cEval = simpAvg w := by
  have hperm' : H.he.permitted n avgFn (List.ofFn w).length := by
    simpa [List.length_ofFn] using hperm
  have heq := H.eval_correct hhe hske hdecomp hkey hperm' hpairs hcs' hcEval
  rw [heq, havg, simpAvgList_ofFn]

/-! ### Semi-Honest Threat Model Analysis (§4.2, `main.tex:229-237`) -/

/-- **Two-client recovery sharpness for `SimpAvg`** (Threat Model §4.2 (i), `main.tex:236`):
when `K = 2`, a semi-honest client holding its own model `w 0` and the decrypted `SimpAvg` global
model uniquely recovers the other client's model `w 1`. Hence non-identifiability of individual
peer models from `SimpAvg` strictly requires `K ≥ 3` clients. -/
theorem clientView_two_clients_recovery {d : ℕ} (w : Fin 2 → Fin d → ℝ) (j : Fin d) :
    w 1 j = 2 * simpAvg w j - w 0 j := by
  simp only [simpAvg, Fin.sum_univ_two, Nat.cast_ofNat]
  ring

private noncomputable def shiftPair {K d : ℕ} (i₁ i₂ : Fin K) (δ : Fin d → ℝ)
    (w : Fin K → Fin d → ℝ) : Fin K → Fin d → ℝ :=
  fun k j ↦
    if k = i₁ then w k j + δ j
    else if k = i₂ then w k j - δ j
    else w k j

private theorem simpAvg_shiftPair {K d : ℕ} {i₁ i₂ : Fin K} (hne : i₁ ≠ i₂)
    (δ : Fin d → ℝ) (w : Fin K → Fin d → ℝ) :
    simpAvg (shiftPair i₁ i₂ δ w) = simpAvg w := by
  classical
  ext j
  simp only [simpAvg]
  congr 1
  have hterm : ∀ k : Fin K,
      shiftPair i₁ i₂ δ w k j =
        w k j + (if k = i₁ then δ j else 0) - (if k = i₂ then δ j else 0) := by
    intro k
    by_cases h1 : k = i₁
    · subst h1
      simp [shiftPair, hne]
    · by_cases h2 : k = i₂
      · subst h2
        simp [shiftPair, h1]
      · simp [shiftPair, h1, h2]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq']

private theorem exists_two_distinct_other {K : ℕ} (hK : 3 ≤ K) (c : Fin K) :
    ∃ i₁ i₂ : Fin K, i₁ ≠ c ∧ i₂ ≠ c ∧ i₁ ≠ i₂ := by
  let a : Fin K := ⟨0, by omega⟩
  let b : Fin K := ⟨1, by omega⟩
  let e : Fin K := ⟨2, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this
  have hae : a ≠ e := by intro h; have := congrArg Fin.val h; simp [a, e] at this
  have hbe : b ≠ e := by intro h; have := congrArg Fin.val h; simp [b, e] at this
  by_cases hca : c = a
  · exact ⟨b, e, by rw [hca]; exact hab.symm, by rw [hca]; exact hae.symm, hbe⟩
  · by_cases hcb : c = b
    · exact ⟨a, e, by rw [hcb]; exact hab, by rw [hcb]; exact hbe.symm, hae⟩
    · exact ⟨a, b, Ne.symm hca, Ne.symm hcb, hab⟩

/-- **Client-view ambiguity for `K ≥ 3` clients** (Threat Model §4.2 (i)):
for any `K ≥ 3`, any client `c`, any weight profile `w`, and any nonzero perturbation `δ`, there
exists a distinct client weight profile `w' ≠ w` with the same local model `w' c = w c` and the
exact same global average `simpAvg w' = simpAvg w`. -/
theorem clientView_three_or_more_ambiguous {K d : ℕ} (hK : 3 ≤ K) (c : Fin K)
    (w : Fin K → Fin d → ℝ) {δ : Fin d → ℝ} (hδ : δ ≠ 0) :
    ∃ w' : Fin K → Fin d → ℝ, w' ≠ w ∧ w' c = w c ∧ simpAvg w' = simpAvg w := by
  obtain ⟨i₁, i₂, h1c, h2c, h12⟩ := exists_two_distinct_other hK c
  refine ⟨shiftPair i₁ i₂ δ w, ?_, ?_, simpAvg_shiftPair h12 δ w⟩
  · intro heq
    apply hδ
    ext j
    have hval := congrFun (congrFun heq i₁) j
    simp only [shiftPair, ↓reduceIte] at hval
    simp only [Pi.zero_apply]
    linarith
  · ext j
    simp [shiftPair, Ne.symm h1c, Ne.symm h2c]

/-- **Infinite client-view privacy fiber for `K ≥ 3` clients** (Threat Model §4.2 (i)):
for `K ≥ 3` and `d > 0`, the set of peer weight profiles producing client `c`'s exact view
`(w c, simpAvg w)` is infinite. -/
theorem clientView_three_or_more_infinite {K d : ℕ} (hK : 3 ≤ K) (hd : 0 < d) (c : Fin K)
    (w : Fin K → Fin d → ℝ) :
    Set.Infinite {w' : Fin K → Fin d → ℝ | w' c = w c ∧ simpAvg w' = simpAvg w} := by
  obtain ⟨i₁, i₂, h1c, h2c, h12⟩ := exists_two_distinct_other hK c
  let j₀ : Fin d := ⟨0, hd⟩
  let emb : ℝ → (Fin K → Fin d → ℝ) := fun t ↦ shiftPair i₁ i₂ (fun _ ↦ t) w
  have hinj : Function.Injective emb := by
    intro t₁ t₂ h
    have hval := congrFun (congrFun h i₁) j₀
    simp only [emb, shiftPair, ↓reduceIte] at hval
    linarith
  have hsub : Set.range emb ⊆
      {w' : Fin K → Fin d → ℝ | w' c = w c ∧ simpAvg w' = simpAvg w} := by
    rintro _ ⟨t, rfl⟩
    refine ⟨?_, simpAvg_shiftPair h12 (fun _ ↦ t) w⟩
    ext j
    simp [emb, shiftPair, Ne.symm h1c, Ne.symm h2c]
  exact (Set.infinite_range_of_injective hinj).mono hsub

/-- **Multi-client, multi-round `FLHHE` server privacy (`WordLoRINDCPA`)** (§4.1–§4.2,
`main.tex:221-237`): over `clients(λ)` clients participating in `rounds(λ)` federated rounds (both
unary polynomial-time schedules), the semi-honest aggregation server observes `clients(λ) *
rounds(λ)` HHE-encrypted client updates `(c_{K_{i,r}}, c_{i,r})`, which are computationally
indistinguishable (`WordLoRINDCPA`) under `WordINDCPA` of `HE` and `DEMOneTimeKeyWordINDCPA` of
`SKE`. -/
theorem flhhe_server_privacy_wordLoRINDCPA
    {keyLen clients rounds heCtBound skeCtBound : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {heEncrypt skeEncrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hheSec : WordINDCPA keyGen heEncrypt)
    (hskeSec : DEMOneTimeKeyWordINDCPA keyLen skeEncrypt)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) keyGen)
    (hhePPT : IsPPTOn (encKeyedInput encBits) encBits (fun p ↦ heEncrypt p.1 p.2.1 p.2.2))
    (hskePPT : IsPPTOn (encKeyedInput encBits) encBits (fun p ↦ skeEncrypt p.1 p.2.1 p.2.2))
    (hheBound : Cslib.PolynomiallyBounded heCtBound)
    (hheLen : ∀ n pk k c, c ∈ (ProbComp.eval (heEncrypt n pk k)).support → c.length ≤ heCtBound n)
    (hskeBound : Cslib.PolynomiallyBounded skeCtBound)
    (hskeLen : ∀ n k msg c, c ∈ (ProbComp.eval (skeEncrypt n k msg)).support →
      c.length ≤ skeCtBound n)
    (hclients : ComputableInPolyTime clients encUnary encUnary)
    (hrounds : ComputableInPolyTime rounds encUnary encUnary) :
    WordLoRINDCPA keyGen (hheWordEncrypt keyLen heEncrypt skeEncrypt)
      (fun n ↦ clients n * rounds n) :=
  hheWordEncrypt_wordLoRINDCPA hheSec hskeSec hkeyLen hkeyGen hhePPT hskePPT
    hheBound hheLen hskeBound hskeLen
    (ComputableInPolyTime.unary_mul.comp (hclients.prod hrounds))

/-! ### Communication Cost Scaling Model (§6, `main.tex:360, 481-571`) -/

/-- Per-client, per-round communication profile recording upload and download sizes (e.g. in MB,
§6, `main.tex:481-498`). -/
@[ext] structure CommProfile where
  /-- Client-to-server upload size per round. -/
  upload : ℝ≥0
  /-- Server-to-client download size per round. -/
  download : ℝ≥0

/-- Per-client, per-round total communication cost `upload + download`. -/
def CommProfile.roundCost (p : CommProfile) : ℝ≥0 :=
  p.upload + p.download

/-- Constructor equation for `CommProfile.roundCost`. -/
@[simp] theorem CommProfile.roundCost_mk (u d : ℝ≥0) :
    (CommProfile.mk u d).roundCost = u + d := by rfl

/-- Total communication cost across `clients` clients and `rounds` rounds (`main.tex:360, 505-560`).
-/
def totalCommCost (p : CommProfile) (clients rounds : ℕ) : ℝ≥0 :=
  (clients : ℝ≥0) * (rounds : ℝ≥0) * p.roundCost

/-- Constructor equation for `totalCommCost`. -/
@[simp] theorem totalCommCost_mk (u d : ℝ≥0) (clients rounds : ℕ) :
    totalCommCost (CommProfile.mk u d) clients rounds =
      (clients : ℝ≥0) * (rounds : ℝ≥0) * (u + d) := by rfl

/-- Reducing client upload size while keeping download size fixed strictly reduces total
communication cost for any positive number of clients and rounds. -/
theorem totalCommCost_lt_of_upload_lt {p₁ p₂ : CommProfile}
    (hup : p₁.upload < p₂.upload) (hdown : p₁.download = p₂.download)
    {clients rounds : ℕ} (hc : 0 < clients) (hr : 0 < rounds) :
    totalCommCost p₁ clients rounds < totalCommCost p₂ clients rounds := by
  have hrc : p₁.roundCost < p₂.roundCost := by
    simp only [CommProfile.roundCost, hdown]
    exact add_lt_add_left hup p₂.download
  have hpos : (0 : ℝ≥0) < (clients : ℝ≥0) * (rounds : ℝ≥0) := by
    positivity
  exact mul_lt_mul_of_pos_left hrc hpos

/-- **Asymptotic factor-of-2 total communication bound** (§6.1, `main.tex:566-571`):
when pure HE has symmetric upload/download (`pHE.upload = pHE.download`) and HHE downloads the same
HE-encrypted global model (`pHHE.download = pHE.download`) while uploading a strictly smaller
positive symmetric ciphertext (`0 < pHHE.upload < pHE.download`), the per-round communication ratio
`pHHE.roundCost / pHE.roundCost` lies strictly in `(1/2, 1)` and exceeds `1/2` by
`pHHE.upload / (2 * pHE.download)`. -/
theorem commCost_hhe_over_he_ratio_bounds {pHHE pHE : CommProfile}
    (hsym : pHE.upload = pHE.download) (hdown : pHHE.download = pHE.download)
    (hu : 0 < pHHE.upload) (hlt : pHHE.upload < pHE.download) :
    (1 / 2 : ℝ) < (pHHE.roundCost : ℝ) / (pHE.roundCost : ℝ) ∧
      (pHHE.roundCost : ℝ) / (pHE.roundCost : ℝ) < 1 ∧
      (pHHE.roundCost : ℝ) / (pHE.roundCost : ℝ) - 1 / 2 =
        (pHHE.upload : ℝ) / (2 * (pHE.download : ℝ)) := by
  have huR : (0 : ℝ) < (pHHE.upload : ℝ) := NNReal.coe_pos.mpr hu
  have hltR : (pHHE.upload : ℝ) < (pHE.download : ℝ) := NNReal.coe_lt_coe.mpr hlt
  have hd : (0 : ℝ) < (pHE.download : ℝ) := huR.trans hltR
  have h2d : (0 : ℝ) < 2 * (pHE.download : ℝ) := by positivity
  have hnum : (pHHE.roundCost : ℝ) = (pHHE.upload : ℝ) + (pHE.download : ℝ) := by
    simp [CommProfile.roundCost, hdown]
  have hden : (pHE.roundCost : ℝ) = (pHE.download : ℝ) + (pHE.download : ℝ) := by
    simp [CommProfile.roundCost, hsym]
  rw [hnum, hden]
  have heq : ((pHHE.upload : ℝ) + (pHE.download : ℝ)) /
      ((pHE.download : ℝ) + (pHE.download : ℝ)) - 1 / 2 =
      (pHHE.upload : ℝ) / (2 * (pHE.download : ℝ)) := by
    field_simp [hd.ne']
    ring
  refine ⟨?_, ?_, heq⟩
  · have hpos : (0 : ℝ) < (pHHE.upload : ℝ) / (2 * (pHE.download : ℝ)) := div_pos huR h2d
    linarith
  · rw [div_lt_one (by linarith : (0 : ℝ) < (pHE.download : ℝ) + (pHE.download : ℝ))]
    linarith

end Papers.arxiv_2507_14853
