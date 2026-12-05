module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin D. Kim, Daniel Alabi, Lav R.
   Varshney, "Scalable Multiterminal Key Agreement via Error-Correcting Codes", arXiv:2512.18025
   (v1), https://arxiv.org/abs/2512.18025v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Circuit.MultiOutput
public import PaperLib.Computability.Complexity.ComputationalIndistinguishability

/-!
# Straight-Line Circuit Composition, PPT Adversaries, and IND-CPA Public-Key Encryption

This module provides straight-line De Morgan circuit composition bounds built on
`BooleanCircuit.HasMultiCircuitSize` and formalizes non-uniform probabilistic polynomial-size (PPT)
adversaries, public-key encryption schemes (`PKEScheme`), correctness (`PKEScheme.IsCorrect`),
IND-CPA security (`PKEScheme.IsINDCPA`, Defs. 7–8), Yao coin-fixing reduction to deterministic
polynomial-size distinguishers, and separation witnesses.

## Main declarations

* `Papers.arxiv_2512_18025.hasCircuitSize_comp`,
  `Papers.arxiv_2512_18025.hasCircuitSize_comp_pi`,
  `Papers.arxiv_2512_18025.hasCircuitSize_comp_pi_fun`,
  `Papers.arxiv_2512_18025.hasCircuitSize_rewire`: sequential and multi-output circuit
  composition bounds via `BooleanCircuit.MultiCircuit`.
* `Papers.arxiv_2512_18025.PKEScheme`: bitstring public-key encryption scheme with
  polynomial-size De Morgan circuits for key generation, encryption, and decryption.
* `Papers.arxiv_2512_18025.PKEScheme.IsCorrect`, `Papers.arxiv_2512_18025.PKEScheme.IsINDCPA`:
  decryption correctness and IND-CPA security against randomized polynomial-size adversaries.
* `Papers.arxiv_2512_18025.PKEScheme.isINDCPA_iff_deterministic`,
  `Papers.arxiv_2512_18025.PKEScheme.IsINDCPA.computationallyIndistinguishable`: equivalence with
  deterministic non-uniform IND-CPA distinguishers and two-message computational
  indistinguishability.
* `Papers.arxiv_2512_18025.identityPKE`, `Papers.arxiv_2512_18025.zeroPKE`: positive and
  negative witnesses separating `IsCorrect` and `IsINDCPA`.

## Source correspondence

* `main.tex` (`arXiv:2512.18025v1`):
  - Def. 7 (`main.tex:221–223`): polynomial-size adversary bounds (`HasCircuitSize`,
    `HasMultiCircuitSize`).
  - Def. 8 (`main.tex:225–229`): `PKEScheme.IsINDCPA`,
    `PKEScheme.isINDCPA_iff_deterministic`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open BooleanCircuit Computability

namespace Papers.arxiv_2512_18025

/-! ### 1. Straight-Line Circuit Composition Combinators -/

section CircuitComposition

/-- Composing a multi-output Boolean-algebra circuit `g : (α → B) → (β → B)` of size `s₁` with a
single-output circuit `d : (β → B) → B` of size `s₂` yields a single-output circuit of size
at most `s₁ + s₂`. -/
theorem hasCircuitSize_comp {α β B : Type*} [BooleanAlgebra B]
    {g : (α → B) → (β → B)} {d : (β → B) → B} {s₁ s₂ : ℕ}
    (hg : HasMultiCircuitSize g s₁) (hd : HasCircuitSize d s₂) :
    HasCircuitSize (fun v ↦ d (g v)) (s₁ + s₂) :=
  (hg.comp (HasMultiCircuitSize.of_hasCircuitSize hd)).hasCircuitSize_apply ()

/-- Composing a `Fintype`-indexed family of single-output circuits `f i : (α → B) → B` each of
size `r` with `d : (ι → B) → B` of size `s` yields circuit size at most `Fintype.card ι * r + s`. -/
theorem hasCircuitSize_comp_pi {α ι B : Type*} [BooleanAlgebra B] [Fintype ι]
    {f : ι → (α → B) → B} {d : (ι → B) → B} {r s : ℕ}
    (hf : ∀ i, HasCircuitSize (f i) r) (hd : HasCircuitSize d s) :
    HasCircuitSize (fun v ↦ d (fun i ↦ f i v)) (Fintype.card ι * r + s) :=
  hasCircuitSize_comp (HasMultiCircuitSize.pi_single hf) hd

/-- Composing a `Fintype`-indexed family of multi-output circuits `g i : (α → B) → (β → B)` each
of size `r` with `d : (ι × β → B) → B` of size `s` yields circuit size at most
`Fintype.card ι * r + s`. -/
theorem hasCircuitSize_comp_pi_fun {α ι β B : Type*} [BooleanAlgebra B] [Fintype ι]
    {g : ι → (α → B) → (β → B)} {d : ((ι × β) → B) → B} {r s : ℕ}
    (hg : ∀ i, HasMultiCircuitSize (g i) r) (hd : HasCircuitSize d s) :
    HasCircuitSize (fun v ↦ d (fun p ↦ g p.1 v p.2)) (Fintype.card ι * r + s) :=
  hasCircuitSize_comp (HasMultiCircuitSize.pi_fun hg) hd

/-- Pulling back inputs along any relabeling map `h : β → α` preserves single-output circuit size
bounds without adding gates. -/
theorem hasCircuitSize_mapInput {α β B : Type*} [BooleanAlgebra B]
    {d : (β → B) → B} {s : ℕ} (hd : HasCircuitSize d s) (h : β → α) :
    HasCircuitSize (fun v : α → B ↦ d (v ∘ h)) s := by
  rcases hd with ⟨C, hC, hev⟩
  exact ⟨C.mapInput h, (C.size_mapInput h).trans_le hC, fun v ↦ (C.eval_mapInput h v).trans (hev _)⟩

/-- Rewiring input coordinates `β` to constants or input wires `α` via `g : β → Bool ⊕ α`
preserves single-output Boolean circuit size bounds without adding gates. -/
theorem hasCircuitSize_rewire {α β : Type*} {d : (β → Bool) → Bool} {s : ℕ}
    (hd : HasCircuitSize d s) (g : β → Bool ⊕ α) :
    HasCircuitSize (fun v : α → Bool ↦ d (fun y ↦ match g y with | .inl b => b | .inr x => v x))
      s := by
  have h := hasCircuitSize_comp (HasMultiCircuitSize.of_wire_bool g) hd
  rw [Nat.zero_add] at h
  rw [BooleanCircuit.hasCircuitSize_iff] at h ⊢
  rcases h with ⟨C, hs, hev⟩
  refine ⟨C, hs, fun v ↦ (hev v).trans (congrArg d (funext fun y ↦ ?_))⟩
  cases g y <;> rfl

/-- Rewiring input coordinates of a multi-output operator `f : (β → Bool) → (γ → Bool)` via
`g : β → Bool ⊕ α` preserves multi-output Boolean circuit size bounds without adding gates. -/
theorem hasMultiCircuitSize_rewire {α β γ : Type*} {f : (β → Bool) → (γ → Bool)} {s : ℕ}
    (hf : HasMultiCircuitSize f s) (g : β → Bool ⊕ α) :
    HasMultiCircuitSize
      (fun v : α → Bool ↦ f (fun y ↦ match g y with | .inl b => b | .inr x => v x)) s := by
  have h := (HasMultiCircuitSize.of_wire_bool g).comp hf
  rw [Nat.zero_add] at h
  refine h.congr fun v ↦ congrArg f (funext fun y ↦ ?_)
  cases g y <;> rfl

end CircuitComposition

/-! ### 2. Public-Key Encryption Schemes and IND-CPA Security (Defs. 7–8) -/

section PublicKeyEncryption

/-- A non-uniform public-key encryption scheme indexed by security parameter `n : ℕ` (`Defs. 7–8`,
`main.tex:221–229`): bitstring lengths and polynomial-size straight-line Boolean circuit families
for key generation, encryption, and decryption. -/
@[ext]
structure PKEScheme where
  /-- Public key bit-length as a function of security parameter `n`. -/
  pkLen : ℕ → ℕ
  /-- Secret key bit-length as a function of security parameter `n`. -/
  skLen : ℕ → ℕ
  /-- Plaintext bit-length as a function of security parameter `n`. -/
  msgLen : ℕ → ℕ
  /-- Ciphertext bit-length as a function of security parameter `n`. -/
  ctLen : ℕ → ℕ
  /-- Key-generation coin bit-length. -/
  kgCoinLen : ℕ → ℕ
  /-- Encryption coin bit-length. -/
  encCoinLen : ℕ → ℕ
  /-- Deterministic key-generation circuit map outputting `(pk, sk)`. -/
  keyGen : ∀ n : ℕ, (Fin (kgCoinLen n) → Bool) → (Fin (pkLen n) ⊕ Fin (skLen n) → Bool)
  /-- Deterministic encryption circuit map on `(pk, msg, encCoins)`. -/
  enc :
    ∀ n : ℕ,
      (Fin (pkLen n) ⊕ (Fin (msgLen n) ⊕ Fin (encCoinLen n)) → Bool) → (Fin (ctLen n) → Bool)
  /-- Deterministic decryption circuit map on `(sk, ct)`. -/
  dec : ∀ n : ℕ, (Fin (skLen n) ⊕ Fin (ctLen n) → Bool) → (Fin (msgLen n) → Bool)
  /-- Polynomial upper bound on key-generation circuit size. -/
  kgSizePoly : Polynomial ℕ
  /-- Polynomial upper bound on encryption circuit size. -/
  encSizePoly : Polynomial ℕ
  /-- Polynomial upper bound on decryption circuit size. -/
  decSizePoly : Polynomial ℕ
  /-- Key-generation circuit complexity bound. -/
  keyGen_hasSize : ∀ n : ℕ, HasMultiCircuitSize (keyGen n) (kgSizePoly.eval n)
  /-- Encryption circuit complexity bound. -/
  enc_hasSize : ∀ n : ℕ, HasMultiCircuitSize (enc n) (encSizePoly.eval n)
  /-- Decryption circuit complexity bound. -/
  dec_hasSize : ∀ n : ℕ, HasMultiCircuitSize (dec n) (decSizePoly.eval n)

namespace PKEScheme

/-- Public key produced from key-generation coins `r`. -/
def pkGen (pke : PKEScheme) (n : ℕ) (r : Fin (pke.kgCoinLen n) → Bool) :
    Fin (pke.pkLen n) → Bool :=
  (pke.keyGen n r) ∘ Sum.inl

/-- Definitional unfolding of `PKEScheme.pkGen`. -/
theorem pkGen_def (pke : PKEScheme) (n : ℕ) (r : Fin (pke.kgCoinLen n) → Bool) :
    pke.pkGen n r = (pke.keyGen n r) ∘ Sum.inl := by
  rfl

/-- Secret key produced from key-generation coins `r`. -/
def skGen (pke : PKEScheme) (n : ℕ) (r : Fin (pke.kgCoinLen n) → Bool) :
    Fin (pke.skLen n) → Bool :=
  (pke.keyGen n r) ∘ Sum.inr

/-- Definitional unfolding of `PKEScheme.skGen`. -/
theorem skGen_def (pke : PKEScheme) (n : ℕ) (r : Fin (pke.kgCoinLen n) → Bool) :
    pke.skGen n r = (pke.keyGen n r) ∘ Sum.inr := by
  rfl

/-- Curried encryption map taking `(pk, msg, coins)`. -/
def encFun (pke : PKEScheme) (n : ℕ) (pk : Fin (pke.pkLen n) → Bool)
    (msg : Fin (pke.msgLen n) → Bool) (coins : Fin (pke.encCoinLen n) → Bool) :
    Fin (pke.ctLen n) → Bool :=
  pke.enc n (Sum.elim pk (Sum.elim msg coins))

/-- Definitional unfolding of `PKEScheme.encFun`. -/
theorem encFun_def (pke : PKEScheme) (n : ℕ) (pk : Fin (pke.pkLen n) → Bool)
    (msg : Fin (pke.msgLen n) → Bool) (coins : Fin (pke.encCoinLen n) → Bool) :
    pke.encFun n pk msg coins = pke.enc n (Sum.elim pk (Sum.elim msg coins)) := by
  rfl

/-- Curried decryption map taking `(sk, ct)`. -/
def decFun (pke : PKEScheme) (n : ℕ) (sk : Fin (pke.skLen n) → Bool)
    (ct : Fin (pke.ctLen n) → Bool) : Fin (pke.msgLen n) → Bool :=
  pke.dec n (Sum.elim sk ct)

/-- Definitional unfolding of `PKEScheme.decFun`. -/
theorem decFun_def (pke : PKEScheme) (n : ℕ) (sk : Fin (pke.skLen n) → Bool)
    (ct : Fin (pke.ctLen n) → Bool) :
    pke.decFun n sk ct = pke.dec n (Sum.elim sk ct) := by
  rfl

/-- Fixing `msg` and `coins` in `encFun n pk msg coins` preserves the multi-output encryption
circuit size bound `pke.encSizePoly.eval n`. -/
theorem encFun_hasMultiCircuitSize_pk (pke : PKEScheme) (n : ℕ)
    (msg : Fin (pke.msgLen n) → Bool) (coins : Fin (pke.encCoinLen n) → Bool) :
    HasMultiCircuitSize (fun pk ↦ pke.encFun n pk msg coins) (pke.encSizePoly.eval n) := by
  let g : Fin (pke.pkLen n) ⊕ (Fin (pke.msgLen n) ⊕ Fin (pke.encCoinLen n)) →
      Bool ⊕ Fin (pke.pkLen n) := fun x ↦
    match x with
    | .inl i => .inr i
    | .inr (.inl j) => .inl (msg j)
    | .inr (.inr k) => .inl (coins k)
  refine (hasMultiCircuitSize_rewire (pke.enc_hasSize n) g).congr fun pk ↦ ?_
  rw [encFun_def]
  congr 1
  ext x
  rcases x with i | (j | k) <;> rfl

/-- Exact decryption correctness of a public-key encryption scheme. -/
def IsCorrect (pke : PKEScheme) : Prop :=
  ∀ (n : ℕ) (kgCoins : Fin (pke.kgCoinLen n) → Bool) (encCoins : Fin (pke.encCoinLen n) → Bool)
    (msg : Fin (pke.msgLen n) → Bool),
      pke.decFun n (pke.skGen n kgCoins) (pke.encFun n (pke.pkGen n kgCoins) msg encCoins) = msg

/-- Definitional unfolding of `PKEScheme.IsCorrect`. -/
theorem isCorrect_def (pke : PKEScheme) :
    pke.IsCorrect =
      ∀ (n : ℕ) (kgCoins : Fin (pke.kgCoinLen n) → Bool) (encCoins : Fin (pke.encCoinLen n) → Bool)
        (msg : Fin (pke.msgLen n) → Bool),
          pke.decFun n (pke.skGen n kgCoins)
            (pke.encFun n (pke.pkGen n kgCoins) msg encCoins) = msg := by
  rfl

/-- Public-key distribution `PK_n`. -/
def pubKeyPMF (pke : PKEScheme) (n : ℕ) : PMF (Fin (pke.pkLen n) → Bool) :=
  (PMF.uniformFintype (Fin (pke.kgCoinLen n) → Bool)).map (pke.pkGen n)

/-- Definitional unfolding of `PKEScheme.pubKeyPMF`. -/
theorem pubKeyPMF_def (pke : PKEScheme) (n : ℕ) :
    pke.pubKeyPMF n = (PMF.uniformFintype (Fin (pke.kgCoinLen n) → Bool)).map (pke.pkGen n) := by
  rfl

/-- Encryption distribution `Enc_pk(msg)` under fixed public key `pk`. -/
def encPMF (pke : PKEScheme) (n : ℕ) (pk : Fin (pke.pkLen n) → Bool)
    (msg : Fin (pke.msgLen n) → Bool) : PMF (Fin (pke.ctLen n) → Bool) :=
  (PMF.uniformFintype (Fin (pke.encCoinLen n) → Bool)).map (pke.encFun n pk msg)

/-- Definitional unfolding of `PKEScheme.encPMF`. -/
theorem encPMF_def (pke : PKEScheme) (n : ℕ) (pk : Fin (pke.pkLen n) → Bool)
    (msg : Fin (pke.msgLen n) → Bool) :
    pke.encPMF n pk msg =
      (PMF.uniformFintype (Fin (pke.encCoinLen n) → Bool)).map (pke.encFun n pk msg) := by
  rfl

/-- Joint public-key and ciphertext distribution `(pk, Enc_pk(m n))`. -/
def pubEncPMF (pke : PKEScheme) (m : ∀ n : ℕ, Fin (pke.msgLen n) → Bool) (n : ℕ) :
    PMF (Fin (pke.pkLen n) ⊕ Fin (pke.ctLen n) → Bool) :=
  (pke.pubKeyPMF n).bind fun pk ↦ (pke.encPMF n pk (m n)).map fun ct ↦ Sum.elim pk ct

/-- Definitional unfolding of `PKEScheme.pubEncPMF`. -/
theorem pubEncPMF_def (pke : PKEScheme) (m : ∀ n : ℕ, Fin (pke.msgLen n) → Bool) (n : ℕ) :
    pke.pubEncPMF m n =
      (pke.pubKeyPMF n).bind fun pk ↦ (pke.encPMF n pk (m n)).map fun ct ↦ Sum.elim pk ct := by
  rfl

/-- Randomized IND-CPA experiment distribution on bit `b : Bool` against challenge sampler `M`
and distinguisher `D`, returning `D`'s guess `Bool`. -/
def indCPAExpPMF (pke : PKEScheme) (n : ℕ) (cM cD : ℕ)
    (M : (Fin (pke.pkLen n) ⊕ Fin cM → Bool) → (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n) → Bool))
    (D : ((Fin (pke.pkLen n) ⊕ (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n)) ⊕ Fin (pke.ctLen n)) ⊕
      Fin cD → Bool) → Bool) (b : Bool) : PMF Bool :=
  (pke.pubKeyPMF n).bind fun pk ↦
    (PMF.uniformFintype (Fin cM → Bool)).bind fun rM ↦
      let msgs := M (Sum.elim pk rM)
      let mb := bif b then msgs ∘ Sum.inr else msgs ∘ Sum.inl
      (pke.encPMF n pk mb).bind fun ct ↦
        (PMF.uniformFintype (Fin cD → Bool)).map fun rD ↦
          D (Sum.elim (Sum.elim pk (Sum.elim msgs ct)) rD)

/-- Definitional unfolding of `PKEScheme.indCPAExpPMF`. -/
theorem indCPAExpPMF_def (pke : PKEScheme) (n : ℕ) (cM cD : ℕ)
    (M : (Fin (pke.pkLen n) ⊕ Fin cM → Bool) → (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n) → Bool))
    (D : ((Fin (pke.pkLen n) ⊕ (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n)) ⊕ Fin (pke.ctLen n)) ⊕
      Fin cD → Bool) → Bool) (b : Bool) :
    pke.indCPAExpPMF n cM cD M D b =
      (pke.pubKeyPMF n).bind fun pk ↦
        (PMF.uniformFintype (Fin cM → Bool)).bind fun rM ↦
          let msgs := M (Sum.elim pk rM)
          let mb := bif b then msgs ∘ Sum.inr else msgs ∘ Sum.inl
          (pke.encPMF n pk mb).bind fun ct ↦
            (PMF.uniformFintype (Fin cD → Bool)).map fun rD ↦
              D (Sum.elim (Sum.elim pk (Sum.elim msgs ct)) rD) := by
  rfl

/-- Success probability `Pr[b' = b]` in the IND-CPA guessing game with uniform `b ← {false, true}`
(Def. 8, `main.tex:225–229`). -/
def indCPAGuessingProb (pke : PKEScheme) (n : ℕ) (cM cD : ℕ)
    (M : (Fin (pke.pkLen n) ⊕ Fin cM → Bool) → (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n) → Bool))
    (D : ((Fin (pke.pkLen n) ⊕ (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n)) ⊕ Fin (pke.ctLen n)) ⊕
      Fin cD → Bool) → Bool) : ℝ :=
  (1 / 2 : ℝ) * ((pke.indCPAExpPMF n cM cD M D false false).toReal +
    (pke.indCPAExpPMF n cM cD M D true true).toReal)

/-- Exact relation between guessing probability bias `Pr[guess = b] - 1/2` and the left-or-right
acceptance gap `Pr[D(..., Enc(m_1)) = true] - Pr[D(..., Enc(m_0)) = true]`. -/
theorem indCPAGuessingProb_sub_half (pke : PKEScheme) (n : ℕ) (cM cD : ℕ)
    (M : (Fin (pke.pkLen n) ⊕ Fin cM → Bool) → (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n) → Bool))
    (D : ((Fin (pke.pkLen n) ⊕ (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n)) ⊕ Fin (pke.ctLen n)) ⊕
      Fin cD → Bool) → Bool) :
    pke.indCPAGuessingProb n cM cD M D - (1 / 2 : ℝ) =
      (1 / 2 : ℝ) * ((pke.indCPAExpPMF n cM cD M D true true).toReal -
        (pke.indCPAExpPMF n cM cD M D false true).toReal) := by
  have hsum : (pke.indCPAExpPMF n cM cD M D false true).toReal +
      (pke.indCPAExpPMF n cM cD M D false false).toReal = 1 := by
    have h0 := (pke.indCPAExpPMF n cM cD M D false).tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at h0
    rw [← ENNReal.toReal_add ((pke.indCPAExpPMF _ _ _ _ _ false).apply_ne_top true)
      ((pke.indCPAExpPMF _ _ _ _ _ false).apply_ne_top false), h0, ENNReal.toReal_one]
  rw [indCPAGuessingProb]
  linarith

/-- **IND-CPA security** (Def. 8, `main.tex:225–229`): no randomized polynomial-size adversary
`(M, D)` choosing two equal-length messages `(m_0, m_1)` of its choice can guess the challenge bit
with probability non-negligibly better than `1/2`. -/
def IsINDCPA (pke : PKEScheme) : Prop :=
  ∀ (pM qM pD qD : Polynomial ℕ)
    (M : ∀ n : ℕ, (Fin (pke.pkLen n) ⊕ Fin (qM.eval n) → Bool) →
      (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n) → Bool))
    (D : ∀ n : ℕ,
      ((Fin (pke.pkLen n) ⊕ (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n)) ⊕ Fin (pke.ctLen n)) ⊕
        Fin (qD.eval n) → Bool) → Bool),
    (∀ n, HasMultiCircuitSize (M n) (pM.eval n)) →
    (∀ n, HasCircuitSize (D n) (pD.eval n)) →
      IsNegligible fun n ↦ |pke.indCPAGuessingProb n (qM.eval n) (qD.eval n) (M n) (D n) - 1 / 2|

/-- Definitional unfolding of `PKEScheme.IsINDCPA`. -/
theorem isINDCPA_def (pke : PKEScheme) :
    pke.IsINDCPA =
      ∀ (pM qM pD qD : Polynomial ℕ)
        (M : ∀ n : ℕ, (Fin (pke.pkLen n) ⊕ Fin (qM.eval n) → Bool) →
          (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n) → Bool))
        (D : ∀ n : ℕ,
          ((Fin (pke.pkLen n) ⊕ (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n)) ⊕ Fin (pke.ctLen n)) ⊕
            Fin (qD.eval n) → Bool) → Bool),
        (∀ n, HasMultiCircuitSize (M n) (pM.eval n)) →
        (∀ n, HasCircuitSize (D n) (pD.eval n)) →
          IsNegligible fun n ↦
            |pke.indCPAGuessingProb n (qM.eval n) (qD.eval n) (M n) (D n) - 1 / 2| := by
  rfl

private lemma toReal_indCPAExpPMF_eq_avg {α : Type*} [Fintype α]
    (μ : PMF α) (f : α → PMF Bool) (b : Bool) :
    ((μ.bind f) b).toReal = ∑ a : α, (μ a).toReal * ((f a) b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
  · exact fun a _ ↦ ENNReal.mul_ne_top (μ.apply_ne_top a) ((f a).apply_ne_top b)

private lemma pmf_map_const' {α β : Type*} (p : PMF α) (b : β) :
    p.map (fun _ ↦ b) = PMF.pure b :=
  PMF.map_const p b

/-- Fixing random coins in a randomized IND-CPA adversary yields a deterministic polynomial-size
IND-CPA adversary (`M`, `D` with `cM = cD = 0`) achieving at least the same advantage. -/
theorem isINDCPA_iff_deterministic (pke : PKEScheme) :
    pke.IsINDCPA ↔
      ∀ (pM pD : Polynomial ℕ)
        (M : ∀ n : ℕ, (Fin (pke.pkLen n) ⊕ Fin 0 → Bool) →
          (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n) → Bool))
        (D : ∀ n : ℕ,
          ((Fin (pke.pkLen n) ⊕ (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n)) ⊕ Fin (pke.ctLen n)) ⊕
            Fin 0 → Bool) → Bool),
        (∀ n, HasMultiCircuitSize (M n) (pM.eval n)) →
        (∀ n, HasCircuitSize (D n) (pD.eval n)) →
          IsNegligible fun n ↦
            |(pke.indCPAExpPMF n 0 0 (M n) (D n) true true).toReal -
              (pke.indCPAExpPMF n 0 0 (M n) (D n) false true).toReal| := by
  constructor
  · intro h pM pD M D hM hD
    let M' : ∀ n : ℕ, (Fin (pke.pkLen n) ⊕ Fin ((0 : Polynomial ℕ).eval n) → Bool) →
        (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n) → Bool) :=
      fun n v ↦ M n (Sum.elim (v ∘ Sum.inl) Fin.elim0)
    let D' : ∀ n : ℕ,
        ((Fin (pke.pkLen n) ⊕ (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n)) ⊕ Fin (pke.ctLen n)) ⊕
          Fin ((0 : Polynomial ℕ).eval n) → Bool) → Bool :=
      fun n v ↦ D n (Sum.elim (v ∘ Sum.inl) Fin.elim0)
    have hM' : ∀ n, HasMultiCircuitSize (M' n) (pM.eval n) := fun n ↦ by
      let g : Fin (pke.pkLen n) ⊕ Fin 0 →
          Bool ⊕ (Fin (pke.pkLen n) ⊕ Fin ((0 : Polynomial ℕ).eval n)) := fun x ↦
        match x with | .inl i => .inr (.inl i) | .inr j => Fin.elim0 j
      refine (hasMultiCircuitSize_rewire (hM n) g).congr fun v ↦ ?_
      dsimp only [M']
      congr 1; ext x
      rcases x with i | j
      · rfl
      · exact Fin.elim0 j
    have hD' : ∀ n, HasCircuitSize (D' n) (pD.eval n) := fun n ↦ by
      let g : (Fin (pke.pkLen n) ⊕ (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n)) ⊕
            Fin (pke.ctLen n)) ⊕ Fin 0 →
          Bool ⊕ ((Fin (pke.pkLen n) ⊕ (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n)) ⊕
            Fin (pke.ctLen n)) ⊕ Fin ((0 : Polynomial ℕ).eval n)) := fun x ↦
        match x with | .inl i => .inr (.inl i) | .inr j => Fin.elim0 j
      rw [BooleanCircuit.hasCircuitSize_iff]
      rcases hasCircuitSize_rewire (hD n) g with ⟨C, hs, hev⟩
      refine ⟨C, hs, fun v ↦ (hev v).trans (congrArg (D n) (funext fun x ↦ ?_))⟩
      rcases x with i | j
      · rfl
      · exact Fin.elim0 j
    have hneg := h pM 0 pD 0 M' D' hM' hD'
    have hmul := hneg.const_mul 2
    refine hmul.mono ⟨0, fun n _ ↦ ?_⟩
    have heq : ∀ b : Bool,
        pke.indCPAExpPMF n ((0 : Polynomial ℕ).eval n) ((0 : Polynomial ℕ).eval n)
            (M' n) (D' n) b =
          pke.indCPAExpPMF n 0 0 (M n) (D n) b := fun b ↦ by
      rw [indCPAExpPMF_def, indCPAExpPMF_def]
      refine congrArg (PMF.bind (pke.pubKeyPMF n)) (funext fun pk ↦ ?_)
      have hM_arg : ∀ r : Fin ((0 : Polynomial ℕ).eval n) → Bool,
          M' n (Sum.elim pk r) = M n (Sum.elim pk Fin.elim0) := fun _ ↦ rfl
      have hM_arg0 : ∀ r : Fin 0 → Bool,
          M n (Sum.elim pk r) = M n (Sum.elim pk Fin.elim0) := fun r ↦ by
        congr 1; ext x; rcases x with i | j
        · rfl
        · exact Fin.elim0 j
      have hD_arg : ∀ msgs ct (r : Fin ((0 : Polynomial ℕ).eval n) → Bool),
          D' n (Sum.elim (Sum.elim pk (Sum.elim msgs ct)) r) =
            D n (Sum.elim (Sum.elim pk (Sum.elim msgs ct)) Fin.elim0) := fun _ _ _ ↦ rfl
      have hD_arg0 : ∀ msgs ct (r : Fin 0 → Bool),
          D n (Sum.elim (Sum.elim pk (Sum.elim msgs ct)) r) =
            D n (Sum.elim (Sum.elim pk (Sum.elim msgs ct)) Fin.elim0) := fun msgs ct r ↦ by
        congr 1; ext x; rcases x with i | j
        · rfl
        · exact Fin.elim0 j
      dsimp only
      simp_rw [hM_arg, hM_arg0, hD_arg, hD_arg0, pmf_map_const', PMF.bind_const]
    rw [indCPAGuessingProb_sub_half, heq true, heq false, abs_abs, abs_mul, abs_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [abs_nonneg ((pke.indCPAExpPMF n 0 0 (M n) (D n) true true).toReal -
      (pke.indCPAExpPMF n 0 0 (M n) (D n) false true).toReal)]
  · intro hdet pM qM pD qD M D hM hD
    have hex : ∀ n : ℕ, ∃ (rM : Fin (qM.eval n) → Bool) (rD : Fin (qD.eval n) → Bool),
        let M' : (Fin (pke.pkLen n) ⊕ Fin 0 → Bool) →
            (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n) → Bool) :=
          fun v ↦ M n (Sum.elim (v ∘ Sum.inl) rM)
        let D' : ((Fin (pke.pkLen n) ⊕ (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n)) ⊕
            Fin (pke.ctLen n)) ⊕ Fin 0 → Bool) → Bool :=
          fun v ↦ D n (Sum.elim (v ∘ Sum.inl) rD)
        |(pke.indCPAExpPMF n (qM.eval n) (qD.eval n) (M n) (D n) true true).toReal -
          (pke.indCPAExpPMF n (qM.eval n) (qD.eval n) (M n) (D n) false true).toReal| ≤
        |(pke.indCPAExpPMF n 0 0 M' D' true true).toReal -
          (pke.indCPAExpPMF n 0 0 M' D' false true).toReal| := by
      intro n
      let fCoin (c : (Fin (qM.eval n) → Bool) × (Fin (qD.eval n) → Bool)) : ℝ :=
        let M' : (Fin (pke.pkLen n) ⊕ Fin 0 → Bool) →
            (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n) → Bool) :=
          fun v ↦ M n (Sum.elim (v ∘ Sum.inl) c.1)
        let D' : ((Fin (pke.pkLen n) ⊕ (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n)) ⊕
            Fin (pke.ctLen n)) ⊕ Fin 0 → Bool) → Bool :=
          fun v ↦ D n (Sum.elim (v ∘ Sum.inl) c.2)
        (pke.indCPAExpPMF n 0 0 M' D' true true).toReal -
          (pke.indCPAExpPMF n 0 0 M' D' false true).toReal
      obtain ⟨c₀, _, hc₀⟩ := Finset.exists_max_image Finset.univ
        (fun c ↦ |fCoin c|) Finset.univ_nonempty
      refine ⟨c₀.1, c₀.2, ?_⟩
      let R₁ := PMF.uniformFintype (Fin (qM.eval n) → Bool)
      let R₂ := PMF.uniformFintype (Fin (qD.eval n) → Bool)
      have hcomm : ∀ (b : Bool),
          (pke.indCPAExpPMF n (qM.eval n) (qD.eval n) (M n) (D n) b true).toReal =
            ∑ c : (Fin (qM.eval n) → Bool) × (Fin (qD.eval n) → Bool),
              (R₁ c.1).toReal * (R₂ c.2).toReal *
                (pke.indCPAExpPMF n 0 0 (fun v ↦ M n (Sum.elim (v ∘ Sum.inl) c.1))
                  (fun v ↦ D n (Sum.elim (v ∘ Sum.inl) c.2)) b true).toReal := by
        intro b
        rw [indCPAExpPMF_def]
        have hswap1 :
            ((pke.pubKeyPMF n).bind fun pk ↦ R₁.bind fun rM ↦
              (pke.encPMF n pk (bif b then M n (Sum.elim pk rM) ∘ Sum.inr else
                M n (Sum.elim pk rM) ∘ Sum.inl)).bind fun ct ↦ R₂.map fun rD ↦
                  D n (Sum.elim (Sum.elim pk (Sum.elim (M n (Sum.elim pk rM)) ct)) rD)) =
            R₁.bind fun rM ↦ R₂.bind fun rD ↦
              (pke.pubKeyPMF n).bind fun pk ↦
                (pke.encPMF n pk (bif b then M n (Sum.elim pk rM) ∘ Sum.inr else
                  M n (Sum.elim pk rM) ∘ Sum.inl)).map fun ct ↦
                    D n (Sum.elim (Sum.elim pk (Sum.elim (M n (Sum.elim pk rM)) ct)) rD) := by
          rw [PMF.bind_comm]
          refine congrArg (PMF.bind R₁) (funext fun rM ↦ ?_)
          have h1 : ∀ pk,
              ((pke.encPMF n pk (bif b then M n (Sum.elim pk rM) ∘ Sum.inr else
                  M n (Sum.elim pk rM) ∘ Sum.inl)).bind fun ct ↦ R₂.map fun rD ↦
                    D n (Sum.elim (Sum.elim pk (Sum.elim (M n (Sum.elim pk rM)) ct)) rD)) =
              R₂.bind fun rD ↦
                (pke.encPMF n pk (bif b then M n (Sum.elim pk rM) ∘ Sum.inr else
                  M n (Sum.elim pk rM) ∘ Sum.inl)).map fun ct ↦
                    D n (Sum.elim (Sum.elim pk (Sum.elim (M n (Sum.elim pk rM)) ct)) rD) := by
            intro pk
            simp only [← PMF.bind_pure_comp]
            exact PMF.bind_comm _ _ _
          simp_rw [h1]
          exact PMF.bind_comm _ _ _
        rw [hswap1, toReal_indCPAExpPMF_eq_avg]
        simp_rw [toReal_indCPAExpPMF_eq_avg R₂, Finset.mul_sum]
        rw [← Fintype.sum_prod_type']
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [mul_assoc]
        congr 1
        have hzero : pke.indCPAExpPMF n 0 0 (fun v ↦ M n (Sum.elim (v ∘ Sum.inl) c.1))
            (fun v ↦ D n (Sum.elim (v ∘ Sum.inl) c.2)) b =
            (pke.pubKeyPMF n).bind fun pk ↦
              (pke.encPMF n pk (bif b then M n (Sum.elim pk c.1) ∘ Sum.inr else
                M n (Sum.elim pk c.1) ∘ Sum.inl)).map fun ct ↦
                  D n (Sum.elim (Sum.elim pk (Sum.elim (M n (Sum.elim pk c.1)) ct)) c.2) := by
          rw [indCPAExpPMF_def]
          refine congrArg (PMF.bind (pke.pubKeyPMF n)) (funext fun pk ↦ ?_)
          have hM_c : ∀ r : Fin 0 → Bool, M n (Sum.elim (Sum.elim pk r ∘ Sum.inl) c.1) =
              M n (Sum.elim pk c.1) := fun _ ↦ rfl
          have hD_c : ∀ msgs ct (r : Fin 0 → Bool),
              D n (Sum.elim (Sum.elim (Sum.elim pk (Sum.elim msgs ct)) r ∘ Sum.inl) c.2) =
                D n (Sum.elim (Sum.elim pk (Sum.elim msgs ct)) c.2) := fun _ _ _ ↦ rfl
          dsimp only
          simp_rw [hM_c, hD_c, pmf_map_const', PMF.bind_const]
          exact PMF.bind_pure_comp _ _
        rw [hzero]
      rw [hcomm true, hcomm false, ← Finset.sum_sub_distrib]
      have hsub : ∀ c : (Fin (qM.eval n) → Bool) × (Fin (qD.eval n) → Bool),
          (R₁ c.1).toReal * (R₂ c.2).toReal *
            (pke.indCPAExpPMF n 0 0 (fun v ↦ M n (Sum.elim (v ∘ Sum.inl) c.1))
              (fun v ↦ D n (Sum.elim (v ∘ Sum.inl) c.2)) true true).toReal -
          (R₁ c.1).toReal * (R₂ c.2).toReal *
            (pke.indCPAExpPMF n 0 0 (fun v ↦ M n (Sum.elim (v ∘ Sum.inl) c.1))
              (fun v ↦ D n (Sum.elim (v ∘ Sum.inl) c.2)) false true).toReal =
          (R₁ c.1).toReal * (R₂ c.2).toReal * fCoin c := fun c ↦ by
        dsimp only [fCoin]
        ring
      simp_rw [hsub]
      have hwt1 : ∑ c : (Fin (qM.eval n) → Bool) × (Fin (qD.eval n) → Bool),
          (R₁ c.1).toReal * (R₂ c.2).toReal = 1 := by
        rw [Fintype.sum_prod_type]
        dsimp only
        rw [← Finset.sum_mul_sum]
        have s1 : ∑ x, (R₁ x).toReal = 1 := by
          have ht := R₁.tsum_coe
          rw [tsum_fintype] at ht
          rw [← ENNReal.toReal_sum (fun x _ ↦ R₁.apply_ne_top x), ht, ENNReal.toReal_one]
        have s2 : ∑ x, (R₂ x).toReal = 1 := by
          have ht := R₂.tsum_coe
          rw [tsum_fintype] at ht
          rw [← ENNReal.toReal_sum (fun x _ ↦ R₂.apply_ne_top x), ht, ENNReal.toReal_one]
        rw [s1, s2, one_mul]
      calc |∑ c, (R₁ c.1).toReal * (R₂ c.2).toReal * fCoin c|
          ≤ ∑ c, |(R₁ c.1).toReal * (R₂ c.2).toReal * fCoin c| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ c, (R₁ c.1).toReal * (R₂ c.2).toReal * |fCoin c| := Finset.sum_congr rfl fun c _ ↦ by
            rw [abs_mul, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
        _ ≤ ∑ c, (R₁ c.1).toReal * (R₂ c.2).toReal * |fCoin c₀| :=
            Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hc₀ c (Finset.mem_univ c))
              (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        _ = |fCoin c₀| := by rw [← Finset.sum_mul, hwt1, one_mul]
    let Mdet : ∀ n : ℕ, (Fin (pke.pkLen n) ⊕ Fin 0 → Bool) →
        (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n) → Bool) :=
      fun n v ↦ M n (Sum.elim (v ∘ Sum.inl) (hex n).choose)
    let Ddet : ∀ n : ℕ,
        ((Fin (pke.pkLen n) ⊕ (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n)) ⊕ Fin (pke.ctLen n)) ⊕
          Fin 0 → Bool) → Bool :=
      fun n v ↦ D n (Sum.elim (v ∘ Sum.inl) (hex n).choose_spec.choose)
    have hMdet : ∀ n, HasMultiCircuitSize (Mdet n) (pM.eval n) := fun n ↦ by
      let g : Fin (pke.pkLen n) ⊕ Fin (qM.eval n) → Bool ⊕ (Fin (pke.pkLen n) ⊕ Fin 0) :=
        fun x ↦ match x with | .inl i => .inr (.inl i) | .inr j => .inl ((hex n).choose j)
      refine (hasMultiCircuitSize_rewire (hM n) g).congr fun v ↦ ?_
      dsimp only [Mdet]
      congr 1
      ext x
      rcases x with i | j <;> rfl
    have hDdet : ∀ n, HasCircuitSize (Ddet n) (pD.eval n) := fun n ↦ by
      let g : (Fin (pke.pkLen n) ⊕ (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n)) ⊕
            Fin (pke.ctLen n)) ⊕ Fin (qD.eval n) →
          Bool ⊕ ((Fin (pke.pkLen n) ⊕ (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n)) ⊕
            Fin (pke.ctLen n)) ⊕ Fin 0) := fun x ↦
        match x with | .inl i => .inr (.inl i) | .inr j => .inl ((hex n).choose_spec.choose j)
      rw [BooleanCircuit.hasCircuitSize_iff]
      rcases hasCircuitSize_rewire (hD n) g with ⟨C, hs, hev⟩
      refine ⟨C, hs, fun v ↦ (hev v).trans (congrArg (D n) (funext fun x ↦ ?_))⟩
      rcases x with i | j <;> rfl
    refine ((hdet pM pD Mdet Ddet hMdet hDdet).const_mul (1 / 2)).mono ⟨0, fun n _ ↦ ?_⟩
    rw [abs_abs, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (abs_nonneg _))]
    calc |pke.indCPAGuessingProb n (qM.eval n) (qD.eval n) (M n) (D n) - 1 / 2|
        = (1 / 2 : ℝ) *
            |(pke.indCPAExpPMF n (qM.eval n) (qD.eval n) (M n) (D n) true true).toReal -
              (pke.indCPAExpPMF n (qM.eval n) (qD.eval n) (M n) (D n) false true).toReal| := by
          rw [indCPAGuessingProb_sub_half, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ (1 / 2 : ℝ) *
            |(pke.indCPAExpPMF n 0 0 (Mdet n) (Ddet n) true true).toReal -
              (pke.indCPAExpPMF n 0 0 (Mdet n) (Ddet n) false true).toReal| :=
          mul_le_mul_of_nonneg_left (hex n).choose_spec.choose_spec (by norm_num)

/-- Every IND-CPA secure PKE scheme produces computationally indistinguishable `(pk, Enc_pk(m_b))`
distributions for any pair of equal-length plaintext sequences `m₀, m₁`. -/
theorem IsINDCPA.computationallyIndistinguishable {pke : PKEScheme} (hsec : pke.IsINDCPA)
    (m₀ m₁ : ∀ n : ℕ, Fin (pke.msgLen n) → Bool) :
    ComputationallyIndistinguishable (pke.pubEncPMF m₀) (pke.pubEncPMF m₁) := by
  rw [computationallyIndistinguishable_iff]
  intro pD D hD
  let M : ∀ n : ℕ, (Fin (pke.pkLen n) ⊕ Fin 0 → Bool) →
      (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n) → Bool) :=
    fun n _ ↦ Sum.elim (m₀ n) (m₁ n)
  let D' : ∀ n : ℕ,
      ((Fin (pke.pkLen n) ⊕ (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n)) ⊕ Fin (pke.ctLen n)) ⊕
        Fin 0 → Bool) → Bool :=
    fun n v ↦ D n (Sum.elim (fun i ↦ v (.inl (.inl i))) (fun j ↦ v (.inl (.inr (.inr j)))))
  have hM : ∀ n, HasMultiCircuitSize (M n) ((0 : Polynomial ℕ).eval n) := fun n ↦ by
    rw [Polynomial.eval_zero]
    exact HasMultiCircuitSize.const_bool _
  have hD' : ∀ n, HasCircuitSize (D' n) (pD.eval n) := fun n ↦ by
    let h : Fin (pke.pkLen n) ⊕ Fin (pke.ctLen n) →
        ((Fin (pke.pkLen n) ⊕ (Fin (pke.msgLen n) ⊕ Fin (pke.msgLen n)) ⊕ Fin (pke.ctLen n)) ⊕
          Fin 0) := fun s ↦
      match s with | .inl i => .inl (.inl i) | .inr j => .inl (.inr (.inr j))
    have hmap := hasCircuitSize_mapInput (hD n) h
    rw [BooleanCircuit.hasCircuitSize_iff] at hmap ⊢
    rcases hmap with ⟨C, hs, hev⟩
    refine ⟨C, hs, fun v ↦ (hev v).trans (congrArg (D n) (funext fun x ↦ ?_))⟩
    rcases x with i | j <;> rfl
  have hdet := (pke.isINDCPA_iff_deterministic).mp hsec 0 pD M D' hM hD'
  refine hdet.mono ⟨0, fun n _ ↦ ?_⟩
  have hbind : ∀ (b : Bool),
      pke.indCPAExpPMF n 0 0 (M n) (D' n) b =
        (pke.pubEncPMF (if b then m₁ else m₀) n).map (D n) := fun b ↦ by
    rw [indCPAExpPMF_def, pubEncPMF_def, PMF.map_bind]
    refine congrArg (PMF.bind (pke.pubKeyPMF n)) (funext fun pk ↦ ?_)
    have hD_simp : ∀ ct (r : Fin 0 → Bool),
        D' n (Sum.elim (Sum.elim pk (Sum.elim (Sum.elim (m₀ n) (m₁ n)) ct)) r) =
          D n (Sum.elim pk ct) := fun _ _ ↦ rfl
    dsimp only
    simp_rw [M, hD_simp, pmf_map_const', PMF.bind_const]
    have h1 : ∀ (mb : Fin (pke.msgLen n) → Bool),
        ((pke.encPMF n pk mb).bind fun ct ↦ PMF.pure (D n (Sum.elim pk ct))) =
          (pke.encPMF n pk mb).map (D n ∘ Sum.elim pk) := fun mb ↦
      PMF.bind_pure_comp _ _
    rw [h1, ← PMF.map_comp]
    cases b <;> simp
  rw [distinguishingAdvantage_def, hbind true, hbind false]
  simp only [↓reduceIte, Bool.false_eq_true, abs_sub_comm]
  exact le_rfl

/-! ### 3. Positive and Negative Separation Witnesses for `PKEScheme` -/

/-- Plaintext-revealing identity public-key encryption scheme: correct (`IsCorrect`) yet insecure
(`¬ IsINDCPA`). -/
def identityPKE : PKEScheme where
  pkLen _ := 1
  skLen _ := 1
  msgLen _ := 1
  ctLen _ := 1
  kgCoinLen _ := 0
  encCoinLen _ := 0
  keyGen _ _ := fun _ ↦ false
  enc _ v := fun j ↦ v (.inr (.inl j))
  dec _ v := fun j ↦ v (.inr j)
  kgSizePoly := 0
  encSizePoly := 0
  decSizePoly := 0
  keyGen_hasSize n := (HasMultiCircuitSize.const_bool _).mono (by simp)
  enc_hasSize n := (HasMultiCircuitSize.relabel (fun j : Fin 1 ↦ Sum.inr (Sum.inl j))).mono
    (by simp)
  dec_hasSize n := (HasMultiCircuitSize.relabel (fun j : Fin 1 ↦ Sum.inr j)).mono (by simp)

private lemma identityPKE_pkLen (n : ℕ) : identityPKE.pkLen n = 1 := rfl
private lemma identityPKE_skLen (n : ℕ) : identityPKE.skLen n = 1 := rfl
private lemma identityPKE_msgLen (n : ℕ) : identityPKE.msgLen n = 1 := rfl
private lemma identityPKE_ctLen (n : ℕ) : identityPKE.ctLen n = 1 := rfl
private lemma identityPKE_kgCoinLen (n : ℕ) : identityPKE.kgCoinLen n = 0 := rfl
private lemma identityPKE_encCoinLen (n : ℕ) : identityPKE.encCoinLen n = 0 := rfl

private lemma identityPKE_pkGen (n : ℕ) (r : Fin (identityPKE.kgCoinLen n) → Bool) :
    identityPKE.pkGen n r = fun _ ↦ false := by
  rw [PKEScheme.pkGen_def]; rfl

private lemma identityPKE_encFun (n : ℕ) (pk : Fin (identityPKE.pkLen n) → Bool)
    (msg : Fin (identityPKE.msgLen n) → Bool) (r : Fin (identityPKE.encCoinLen n) → Bool) :
    identityPKE.encFun n pk msg r =
      fun j ↦ msg (j.cast (by rw [identityPKE_ctLen, identityPKE_msgLen])) := by
  rw [PKEScheme.encFun_def]
  rfl

private lemma identityPKE_dec_enc (n : ℕ) (kgCoins : Fin (identityPKE.kgCoinLen n) → Bool)
    (encCoins : Fin (identityPKE.encCoinLen n) → Bool)
    (msg : Fin (identityPKE.msgLen n) → Bool) :
    identityPKE.decFun n (identityPKE.skGen n kgCoins)
      (identityPKE.encFun n (identityPKE.pkGen n kgCoins) msg encCoins) = msg := by
  rw [PKEScheme.decFun_def, PKEScheme.encFun_def]
  rfl

/-- `identityPKE` satisfies exact decryption correctness. -/
theorem identityPKE_isCorrect : identityPKE.IsCorrect := by
  intro n kgCoins encCoins msg
  exact identityPKE_dec_enc n kgCoins encCoins msg

/-- `identityPKE` fails IND-CPA security because a size-`0` distinguisher reads the single bit of
the ciphertext directly and distinguishes `m₀ = false` from `m₁ = true` with advantage `1`. -/
theorem not_identityPKE_isINDCPA : ¬ identityPKE.IsINDCPA := by
  intro hsec
  let m₀ : ∀ n : ℕ, Fin (identityPKE.msgLen n) → Bool := fun _ _ ↦ false
  let m₁ : ∀ n : ℕ, Fin (identityPKE.msgLen n) → Bool := fun _ _ ↦ true
  have hind := hsec.computationallyIndistinguishable m₀ m₁
  let i₀ : ∀ n : ℕ, Fin (identityPKE.ctLen n) := fun n ↦ ⟨0, by rw [identityPKE_ctLen]; omega⟩
  let D : ∀ n : ℕ, (Fin (identityPKE.pkLen n) ⊕ Fin (identityPKE.ctLen n) → Bool) → Bool :=
    fun n v ↦ v (.inr (i₀ n))
  have hD : ∀ n, HasCircuitSize (D n) ((0 : Polynomial ℕ).eval n) := fun n ↦
    ⟨Circuit.var (.inr (i₀ n)), by simp, fun v ↦ by simp [D]⟩
  rw [computationallyIndistinguishable_iff] at hind
  have hneg := hind 0 D hD
  have hadv : ∀ n : ℕ, distinguishingAdvantage (identityPKE.pubEncPMF m₀ n)
      (identityPKE.pubEncPMF m₁ n) (D n) = 1 := fun n ↦ by
    have hp : ∀ m : ∀ n, Fin (identityPKE.msgLen n) → Bool,
        identityPKE.pubEncPMF m n =
          PMF.pure (Sum.elim (fun _ ↦ false) (fun j ↦ m n (j.cast (by
            rw [identityPKE_ctLen, identityPKE_msgLen])))) := fun m ↦ by
      simp only [pubEncPMF_def, pubKeyPMF_def, encPMF_def]
      have h0_kg : Nonempty (Fin (identityPKE.kgCoinLen n) → Bool) := inferInstance
      have h0_enc : Nonempty (Fin (identityPKE.encCoinLen n) → Bool) := inferInstance
      have hconst1 : ∀ pk, (PMF.uniformFintype (Fin (identityPKE.encCoinLen n) → Bool)).map
          (identityPKE.encFun n pk (m n)) =
          PMF.pure (fun j ↦ m n (j.cast (by rw [identityPKE_ctLen, identityPKE_msgLen]))) := by
        intro pk
        have henc : identityPKE.encFun n pk (m n) =
            Function.const (Fin (identityPKE.encCoinLen n) → Bool)
              (fun j ↦ m n (j.cast (by rw [identityPKE_ctLen, identityPKE_msgLen]))) :=
          funext fun r ↦ identityPKE_encFun n pk (m n) r
        rw [henc, PMF.map_const]
      simp_rw [hconst1, PMF.pure_map]
      have hpk : identityPKE.pkGen n =
          Function.const (Fin (identityPKE.kgCoinLen n) → Bool) (fun _ ↦ false) :=
        funext fun r ↦ identityPKE_pkGen n r
      rw [hpk, PMF.map_const, PMF.pure_bind]
    rw [distinguishingAdvantage_def, hp m₀, hp m₁, PMF.pure_map, PMF.pure_map]
    simp [D, m₀, m₁]
  simp_rw [hadv] at hneg
  exact not_isNegligible_const_of_ne_zero one_ne_zero hneg

/-- Constant-zero dummy encryption scheme: vacuously IND-CPA secure (`IsINDCPA`) because its
ciphertexts are identically `false`, yet fails decryption correctness (`¬ IsCorrect`). -/
def zeroPKE : PKEScheme where
  pkLen _ := 1
  skLen _ := 1
  msgLen _ := 1
  ctLen _ := 1
  kgCoinLen _ := 0
  encCoinLen _ := 0
  keyGen _ _ := fun _ ↦ false
  enc _ _ := fun _ ↦ false
  dec _ _ := fun _ ↦ false
  kgSizePoly := 0
  encSizePoly := 0
  decSizePoly := 0
  keyGen_hasSize _ := (HasMultiCircuitSize.const_bool _).mono (by simp)
  enc_hasSize _ := (HasMultiCircuitSize.const_bool _).mono (by simp)
  dec_hasSize _ := (HasMultiCircuitSize.const_bool _).mono (by simp)

private lemma zeroPKE_msgLen (n : ℕ) : zeroPKE.msgLen n = 1 := rfl
private lemma zeroPKE_kgCoinLen (n : ℕ) : zeroPKE.kgCoinLen n = 0 := rfl
private lemma zeroPKE_encCoinLen (n : ℕ) : zeroPKE.encCoinLen n = 0 := rfl

/-- `zeroPKE` is trivially IND-CPA secure because encryption ignores the plaintext. -/
theorem zeroPKE_isINDCPA : zeroPKE.IsINDCPA := by
  rw [zeroPKE.isINDCPA_iff_deterministic]
  intro pM pD M D _ _
  have hzero : ∀ n : ℕ,
      (zeroPKE.indCPAExpPMF n 0 0 (M n) (D n) true true).toReal -
        (zeroPKE.indCPAExpPMF n 0 0 (M n) (D n) false true).toReal = 0 := fun n ↦ by
    have heq : zeroPKE.indCPAExpPMF n 0 0 (M n) (D n) true =
        zeroPKE.indCPAExpPMF n 0 0 (M n) (D n) false := by
      rw [indCPAExpPMF_def, indCPAExpPMF_def]
      refine congrArg (PMF.bind (zeroPKE.pubKeyPMF n)) (funext fun pk ↦ ?_)
      refine congrArg (PMF.bind (PMF.uniformFintype (Fin 0 → Bool))) (funext fun rM ↦ ?_)
      dsimp only
      have hct : zeroPKE.encPMF n pk (M n (Sum.elim pk rM) ∘ Sum.inr) =
          zeroPKE.encPMF n pk (M n (Sum.elim pk rM) ∘ Sum.inl) := by
        rw [encPMF_def, encPMF_def]
        rfl
      rw [Bool.cond_true, Bool.cond_false, hct]
    rw [heq, sub_self]
  simp_rw [hzero, abs_zero]
  exact IsNegligible.zero

/-- `zeroPKE` fails decryption correctness on the all-`true` plaintext. -/
theorem not_zeroPKE_isCorrect : ¬ zeroPKE.IsCorrect := by
  intro hcorr
  have h0_kg : ∀ x : Fin (zeroPKE.kgCoinLen 0), False := fun x ↦
    Nat.not_lt_zero _ (by rw [← zeroPKE_kgCoinLen 0]; exact x.isLt)
  have h0_enc : ∀ x : Fin (zeroPKE.encCoinLen 0), False := fun x ↦
    Nat.not_lt_zero _ (by rw [← zeroPKE_encCoinLen 0]; exact x.isLt)
  have h := congrFun
    (hcorr 0 (fun x ↦ False.elim (h0_kg x)) (fun x ↦ False.elim (h0_enc x)) (fun _ ↦ true))
    ⟨0, by rw [zeroPKE_msgLen]; omega⟩
  simp [zeroPKE, decFun] at h

end PKEScheme

end PublicKeyEncryption

end Papers.arxiv_2512_18025

end
