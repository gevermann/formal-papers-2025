module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Bottoni, Giulio Zizzo, Stefano
   Braghin, Alberto Trombetta, "Verifiability and Privacy in Federated Learning through
   Context-Hiding Multi-Key Homomorphic Authenticators", arXiv:2509.05162,
   https://arxiv.org/abs/2509.05162. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Probability.Product
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearMap

import CslibFrontier.Probability.PMF.Bind
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Context-Hiding Multi-Key Linearly Homomorphic Authenticators (Section 3.2)

Formalizes the Context-Hiding Identity-Based Multi-Key Linearly Homomorphic Authenticator
(MK-LHA) interface from Section 3.2 (`subsec:hom_auth`, `main.tex:154-180`) of Bottoni,
Zizzo, Braghin, and Trombetta (`arXiv:2509.05162`), together with a concrete prime-order
bilinear pairing instantiation producing constant-size 3-component authenticators
`σ = (Λ, R, S)` (`main.tex:173`).

## Main definitions

- `Papers.arxiv_2509_05162.MKHomAuth`: abstract MK-LHA scheme (`Setup`, `KeyGen`, `Auth`,
  `Eval`, `Ver`) with semantic correctness (`HomomorphicCorrect`), context-hiding
  (`PerfectContextHiding`, `StatisticallyContextHiding`), multi-column unforgeability
  (`multiColForgeryGame`, `Unforgeable`), and singleton soundness (`SingletonSound`).
- `Papers.arxiv_2509_05162.BilinearPairing`, `Papers.arxiv_2509_05162.zmodBilinearPairing`:
  prime-order non-degenerate bilinear pairing interface and concrete `ZMod p` instance.
- `Papers.arxiv_2509_05162.BilinearSig`, `Papers.arxiv_2509_05162.bilinearMKHomAuth`:
  concrete bilinear MK-LHA construction with 3-component authenticators `(Λ, R, S)` whose size
  is constant (3 elements of `G₁`) independent of vector dimension `d` and client count `|S|`.

## Main results

- `Papers.arxiv_2509_05162.bilinearMKHomAuth_homomorphicCorrect`: exact homomorphic
  verification correctness for arbitrary active client sets `S` and update vectors `x`.
- `Papers.arxiv_2509_05162.bilinearMKHomAuth_perfectContextHiding`: exact information-theoretic
  context-hiding of evaluated authenticators (`evalAuthDist` depends solely on `∑ u, x u`, and
  matches a freshly randomized single-authenticator simulator when `S.Nonempty`).
- `Papers.arxiv_2509_05162.bilinearMKHomAuth_tamper_prob`: exact acceptance probability `1 / p`
  for any subset mismatch `S' ≠ S` (client omission or unauthorized signer injection) or any
  aggregate vector tampering `x' ≠ ∑ u ∈ S, x u`.
- `Papers.arxiv_2509_05162.bilinearMKHomAuth_singletonSound`: exact singleton false-acceptance
  probability `1 / p`.
-/

public section

namespace Papers.arxiv_2509_05162

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

section AbstractMKHomAuth

/-- Context-Hiding Identity-Based Multi-Key Linearly Homomorphic Authenticator (MK-LHA) scheme
(`main.tex:167-178`), parameterized by client identities `Id`, message space `M`, public
parameters `PP`, master secret key `MSK`, client secret key `SK`, verification key `VK`,
and authenticator type `Sig`. -/
@[ext]
structure MKHomAuth (Id M PP MSK SK VK Sig : Type*) where
  /-- `Setup(1^λ)`: generates public parameters `pp` and initialization master secret `msk`. -/
  setup : PMF (PP × MSK)
  /-- `KeyGen(pp, id)`: generates an identity-specific secret/verification key pair. -/
  keyGen : PP → MSK → Id → PMF (SK × VK)
  /-- `Auth(sk_id, x)`: generates a (possibly randomized) authenticator on message `x`. -/
  auth : PP → SK → M → PMF Sig
  /-- `Eval({σ_u}_{u ∈ S})`: homomorphically aggregates authenticators across active set `S`. -/
  eval : PP → (S : Finset Id) → (S → Sig) → Sig
  /-- `Ver({vk_id}_{id ∈ S}, x_agg, σ_agg)`: verifies an aggregated authenticator. -/
  ver : PP → (S : Finset Id) → (S → VK) → M → Sig → Bool

namespace MKHomAuth

variable {Id M PP MSK SK VK Sig : Type*}

/-- Linearly homomorphic multi-key evaluation correctness (`main.tex:161-163,175-177`):
honestly evaluated authenticators verify against the sum of the authenticated messages. -/
def HomomorphicCorrect [AddCommGroup M] (scheme : MKHomAuth Id M PP MSK SK VK Sig) : Prop :=
  ∀ p ∈ scheme.setup.support,
    ∀ (S : Finset Id) (keys : S → SK × VK),
      (∀ u : S, keys u ∈ (scheme.keyGen p.1 p.2 u.1).support) →
      ∀ (x : S → M) (σ : S → Sig),
        (∀ u : S, σ u ∈ (scheme.auth p.1 (keys u).1 (x u)).support) →
        scheme.ver p.1 S (fun u ↦ (keys u).2) (∑ u : S, x u) (scheme.eval p.1 S σ) = true

/-- Semantic elimination for `HomomorphicCorrect`: honestly evaluated authenticators pass `ver`. -/
theorem HomomorphicCorrect.ver_eval [AddCommGroup M]
    {scheme : MKHomAuth Id M PP MSK SK VK Sig} (hcorr : scheme.HomomorphicCorrect)
    {p : PP × MSK} (hp : p ∈ scheme.setup.support)
    (S : Finset Id) (keys : S → SK × VK)
    (hkeys : ∀ u : S, keys u ∈ (scheme.keyGen p.1 p.2 u.1).support)
    (x : S → M) (σ : S → Sig)
    (hσ : ∀ u : S, σ u ∈ (scheme.auth p.1 (keys u).1 (x u)).support) :
    scheme.ver p.1 S (fun u ↦ (keys u).2) (∑ u : S, x u) (scheme.eval p.1 S σ) = true :=
  hcorr p hp S keys hkeys x σ hσ

/-- Singleton correctness corollary for a single client `{u}` (`main.tex:177`). -/
theorem HomomorphicCorrect.singleton [AddCommGroup M]
    {scheme : MKHomAuth Id M PP MSK SK VK Sig} (hcorr : scheme.HomomorphicCorrect)
    {p : PP × MSK} (hp : p ∈ scheme.setup.support)
    (u : Id) {sk : SK} {vk : VK} (hkey : (sk, vk) ∈ (scheme.keyGen p.1 p.2 u).support)
    (x : M) {σ : Sig} (hσ : σ ∈ (scheme.auth p.1 sk x).support) :
    scheme.ver p.1 {u} (fun _ ↦ vk) x (scheme.eval p.1 {u} (fun _ ↦ σ)) = true := by
  have hsum : ∑ _ : ({u} : Finset Id), x = x := by simp
  rw [← hsum]
  exact hcorr p hp {u} (fun _ ↦ (sk, vk)) (fun v ↦ by
    have hv : v.1 = u := Finset.mem_singleton.mp v.2
    simpa [hv] using hkey) (fun _ ↦ x) (fun _ ↦ σ) (fun _ ↦ hσ)

/-- Distribution of the homomorphically evaluated authenticator on messages `x : S → M`. -/
noncomputable def evalAuthDist [Finite Sig] (scheme : MKHomAuth Id M PP MSK SK VK Sig)
    (pp : PP) (S : Finset Id) (sk : S → SK) (x : S → M) : PMF Sig :=
  (PMF.pi fun u : S ↦ scheme.auth pp (sk u) (x u)).map (scheme.eval pp S)

/-- **Perfect Context-Hiding (`main.tex:165,175`)**: For any nonempty active set `S`, the
evaluated authenticator distribution depends solely on the aggregate sum `∑ u : S, x u`,
even given `pp` and all signing keys `sk`. -/
def PerfectContextHiding [AddCommGroup M] [Finite Sig]
    (scheme : MKHomAuth Id M PP MSK SK VK Sig) : Prop :=
  ∀ p ∈ scheme.setup.support,
    ∀ (S : Finset Id), S.Nonempty →
      ∀ (keys : S → SK × VK),
        (∀ u : S, keys u ∈ (scheme.keyGen p.1 p.2 u.1).support) →
        ∀ (x y : S → M), ∑ u : S, x u = ∑ u : S, y u →
          scheme.evalAuthDist p.1 S (fun u ↦ (keys u).1) x =
            scheme.evalAuthDist p.1 S (fun u ↦ (keys u).1) y

/-- Semantic elimination for `PerfectContextHiding`. -/
theorem PerfectContextHiding.evalAuthDist_eq [AddCommGroup M] [Finite Sig]
    {scheme : MKHomAuth Id M PP MSK SK VK Sig} (hch : scheme.PerfectContextHiding)
    {p : PP × MSK} (hp : p ∈ scheme.setup.support)
    (S : Finset Id) (hS : S.Nonempty) (keys : S → SK × VK)
    (hkeys : ∀ u : S, keys u ∈ (scheme.keyGen p.1 p.2 u.1).support)
    (x y : S → M) (hsum : ∑ u : S, x u = ∑ u : S, y u) :
    scheme.evalAuthDist p.1 S (fun u ↦ (keys u).1) x =
      scheme.evalAuthDist p.1 S (fun u ↦ (keys u).1) y :=
  hch p hp S hS keys hkeys x y hsum

/-- **Statistical Context-Hiding**: Evaluated authenticators for equal-sum profiles are
within statistical distance `δ`. -/
def StatisticallyContextHiding [AddCommGroup M] [Fintype Sig]
    (scheme : MKHomAuth Id M PP MSK SK VK Sig) (δ : ℝ≥0) : Prop :=
  ∀ p ∈ scheme.setup.support,
    ∀ (S : Finset Id), S.Nonempty →
      ∀ (keys : S → SK × VK),
        (∀ u : S, keys u ∈ (scheme.keyGen p.1 p.2 u.1).support) →
        ∀ (x y : S → M), ∑ u : S, x u = ∑ u : S, y u →
          PMF.StatisticallyClose
            (scheme.evalAuthDist p.1 S (fun u ↦ (keys u).1) x)
            (scheme.evalAuthDist p.1 S (fun u ↦ (keys u).1) y) δ

/-- Semantic elimination for `StatisticallyContextHiding`. -/
theorem StatisticallyContextHiding.evalAuthDist_close [AddCommGroup M] [Fintype Sig]
    {scheme : MKHomAuth Id M PP MSK SK VK Sig} {δ : ℝ≥0}
    (hch : scheme.StatisticallyContextHiding δ)
    {p : PP × MSK} (hp : p ∈ scheme.setup.support)
    (S : Finset Id) (hS : S.Nonempty) (keys : S → SK × VK)
    (hkeys : ∀ u : S, keys u ∈ (scheme.keyGen p.1 p.2 u.1).support)
    (x y : S → M) (hsum : ∑ u : S, x u = ∑ u : S, y u) :
    PMF.StatisticallyClose
      (scheme.evalAuthDist p.1 S (fun u ↦ (keys u).1) x)
      (scheme.evalAuthDist p.1 S (fun u ↦ (keys u).1) y) δ :=
  hch p hp S hS keys hkeys x y hsum

/-- Perfect context-hiding implies `0`-statistical context-hiding. -/
theorem PerfectContextHiding.toStatisticallyContextHiding [AddCommGroup M] [Fintype Sig]
    {scheme : MKHomAuth Id M PP MSK SK VK Sig} (h : scheme.PerfectContextHiding) :
    scheme.StatisticallyContextHiding 0 := by
  intro p hp S hS keys hkeys x y hsum
  rw [h p hp S hS keys hkeys x y hsum]
  exact PMF.StatisticallyClose.refl _

/-- Multi-column MK-LHA forger: receives public parameters `pp`, bulletin-board verification keys
`vk : S → VK`, and honest column authenticators `σ : Fin m → S → Sig`, and outputs a forged
column index, claimed aggregate vector, and claimed aggregate authenticator. -/
abbrev MultiColForger (Id M PP VK Sig : Type*) (S : Finset Id) (m : ℕ) :=
  PP → (S → VK) → (Fin m → S → Sig) → PMF (Fin m × M × Sig)

/-- Multi-column MK-LHA unforgeability game (`main.tex:177,352-359`): the forger wins iff its
output `(j*, x*, σ*)` verifies under the bulletin-board keys `{vk_u}_{u ∈ S}` while `x*` differs
from the true column aggregate `∑ u : S, X u j*`. -/
noncomputable def multiColForgeryGame [AddCommGroup M] [DecidableEq M]
    [Finite SK] [Finite VK] [Finite Sig]
    (scheme : MKHomAuth Id M PP MSK SK VK Sig) (S : Finset Id) (m : ℕ)
    (X : S → Fin m → M) (forger : MultiColForger Id M PP VK Sig S m) : Game :=
  scheme.setup.bind fun p ↦
    (PMF.pi fun u : S ↦ scheme.keyGen p.1 p.2 u.1).bind fun keys ↦
      (PMF.pi fun j : Fin m ↦
        PMF.pi fun u : S ↦ scheme.auth p.1 (keys u).1 (X u j)).bind fun σ ↦
        (forger p.1 (fun u ↦ (keys u).2) σ).map fun out ↦
          scheme.ver p.1 S (fun u ↦ (keys u).2) out.2.1 out.2.2 &&
            decide (out.2.1 ≠ ∑ u : S, X u out.1)

/-- Concrete multi-column unforgeability of an MK-LHA scheme against admissible forgers. -/
def Unforgeable [AddCommGroup M] [DecidableEq M] [Finite SK] [Finite VK] [Finite Sig]
    (scheme : MKHomAuth Id M PP MSK SK VK Sig) (S : Finset Id) (m : ℕ)
    (X : S → Fin m → M) (Admissible : MultiColForger Id M PP VK Sig S m → Prop)
    (ε : ℝ≥0) : Prop :=
  ∀ forger, Admissible forger →
    Game.succProbability (scheme.multiColForgeryGame S m X forger) ≤ ε

/-- Semantic elimination for `Unforgeable`. -/
theorem Unforgeable.succProbability_le [AddCommGroup M] [DecidableEq M]
    [Finite SK] [Finite VK] [Finite Sig]
    {scheme : MKHomAuth Id M PP MSK SK VK Sig} {S : Finset Id} {m : ℕ}
    {X : S → Fin m → M} {Admissible : MultiColForger Id M PP VK Sig S m → Prop} {ε : ℝ≥0}
    (huf : scheme.Unforgeable S m X Admissible ε)
    {forger : MultiColForger Id M PP VK Sig S m} (hadm : Admissible forger) :
    Game.succProbability (scheme.multiColForgeryGame S m X forger) ≤ ε :=
  huf forger hadm

/-- Equation characterizing `multiColForgeryGame`. -/
theorem multiColForgeryGame_eq [AddCommGroup M] [DecidableEq M]
    [Finite SK] [Finite VK] [Finite Sig]
    (scheme : MKHomAuth Id M PP MSK SK VK Sig) (S : Finset Id) (m : ℕ)
    (X : S → Fin m → M) (forger : MultiColForger Id M PP VK Sig S m) :
    scheme.multiColForgeryGame S m X forger =
      scheme.setup.bind fun p ↦
        (PMF.pi fun u : S ↦ scheme.keyGen p.1 p.2 u.1).bind fun keys ↦
          (PMF.pi fun j : Fin m ↦
            PMF.pi fun u : S ↦ scheme.auth p.1 (keys u).1 (X u j)).bind fun σ ↦
            (forger p.1 (fun u ↦ (keys u).2) σ).map fun out ↦
              scheme.ver p.1 S (fun u ↦ (keys u).2) out.2.1 out.2.2 &&
                decide (out.2.1 ≠ ∑ u : S, X u out.1) := by rfl

/-- Singleton verification game: client `u` authenticates `xReal` and a verifier checks `xClaim`
under `{vk_u}`. -/
noncomputable def singletonVerifyGame (scheme : MKHomAuth Id M PP MSK SK VK Sig)
    (u : Id) (xClaim xReal : M) : Game :=
  scheme.setup.bind fun p ↦
    (scheme.keyGen p.1 p.2 u).bind fun kv ↦
      (scheme.auth p.1 kv.1 xReal).map fun σ ↦
        scheme.ver p.1 {u} (fun _ ↦ kv.2) xClaim (scheme.eval p.1 {u} (fun _ ↦ σ))

/-- Equation characterizing `singletonVerifyGame`. -/
theorem singletonVerifyGame_eq (scheme : MKHomAuth Id M PP MSK SK VK Sig)
    (u : Id) (xClaim xReal : M) :
    scheme.singletonVerifyGame u xClaim xReal =
      scheme.setup.bind fun p ↦
        (scheme.keyGen p.1 p.2 u).bind fun kv ↦
          (scheme.auth p.1 kv.1 xReal).map fun σ ↦
            scheme.ver p.1 {u} (fun _ ↦ kv.2) xClaim (scheme.eval p.1 {u} (fun _ ↦ σ)) := by rfl

/-- Singleton soundness: verifying an honest single-client authenticator for `xReal` against any
distinct message `xClaim ≠ xReal` succeeds with probability at most `ε`. -/
def SingletonSound (scheme : MKHomAuth Id M PP MSK SK VK Sig) (ε : ℝ≥0) : Prop :=
  ∀ (u : Id) (xClaim xReal : M), xClaim ≠ xReal →
    Game.succProbability (scheme.singletonVerifyGame u xClaim xReal) ≤ ε

/-- Semantic elimination for `SingletonSound`. -/
theorem SingletonSound.succProbability_le
    {scheme : MKHomAuth Id M PP MSK SK VK Sig} {ε : ℝ≥0} (hs : scheme.SingletonSound ε)
    (u : Id) {xClaim xReal : M} (hne : xClaim ≠ xReal) :
    Game.succProbability (scheme.singletonVerifyGame u xClaim xReal) ≤ ε :=
  hs u xClaim xReal hne

end MKHomAuth

end AbstractMKHomAuth

section BilinearInstantiation

/-- Prime-order non-degenerate bilinear pairing `e : G₁ × G₂ → G_T` over `ZMod p` (modeling
pairing-friendly groups such as BLS12-381 used in Section 5, `main.tex:367`). -/
@[ext]
structure BilinearPairing (p : ℕ) (G₁ G₂ G_T : Type*)
    [Fact (Nat.Prime p)]
    [AddCommGroup G₁] [Module (ZMod p) G₁]
    [AddCommGroup G₂] [Module (ZMod p) G₂]
    [AddCommGroup G_T] [Module (ZMod p) G_T] where
  /-- Non-degenerate `ZMod p`-bilinear pairing map. -/
  pair : G₁ →ₗ[ZMod p] G₂ →ₗ[ZMod p] G_T
  /-- Generator of the first source group `G₁`. -/
  g₁ : G₁
  /-- Generator of the second source group `G₂`. -/
  g₂ : G₂
  /-- Non-degeneracy: `e(g₁, g₂) ≠ 0`. -/
  pair_gen_ne_zero : pair g₁ g₂ ≠ 0

/-- Concrete non-degenerate prime-field bilinear pairing on `ZMod p`. -/
def zmodBilinearPairing (p : ℕ) [Fact (Nat.Prime p)] :
    BilinearPairing p (ZMod p) (ZMod p) (ZMod p) where
  pair := LinearMap.mul (ZMod p) (ZMod p)
  g₁ := 1
  g₂ := 1
  pair_gen_ne_zero := by simp

/-- Constant-size 3-component homomorphic authenticator `σ = (Λ, R, S)` (`main.tex:173`):
`Λ` binds client identities and message commitments, while `R` and `S` are global blinding
components supporting additive homomorphic aggregation. -/
@[ext]
structure BilinearSig (G₁ : Type*) where
  /-- Identity- and message-binding component `Λ`. -/
  Λ : G₁
  /-- First global homomorphic blinding component `R`. -/
  R : G₁
  /-- Second global homomorphic blinding component `S`. -/
  S : G₁

/-- Number of group elements in each `BilinearSig` (constant `3`, independent of `d` and `|S|`;
`main.tex:173,451,454`). -/
def bilinearSigGroupElements : ℕ := 3

/-- `bilinearSigGroupElements` equals `3`. -/
theorem bilinearSigGroupElements_eq : bilinearSigGroupElements = 3 := by rfl

/-- Equivalence between `BilinearSig G₁` and `G₁ × G₁ × G₁`. -/
def bilinearSigEquiv (G₁ : Type*) : BilinearSig G₁ ≃ G₁ × G₁ × G₁ where
  toFun σ := (σ.Λ, σ.R, σ.S)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instDecidableEqBilinearSig {G₁ : Type*} [DecidableEq G₁] :
    DecidableEq (BilinearSig G₁) :=
  (bilinearSigEquiv G₁).decidableEq

noncomputable instance instFintypeBilinearSig {G₁ : Type*} [Fintype G₁] :
    Fintype (BilinearSig G₁) :=
  Fintype.ofEquiv _ (bilinearSigEquiv G₁).symm

instance instFiniteBilinearSig {G₁ : Type*} [Finite G₁] : Finite (BilinearSig G₁) :=
  Finite.of_equiv _ (bilinearSigEquiv G₁).symm

instance instAddCommGroupBilinearSig {G₁ : Type*} [AddCommGroup G₁] :
    AddCommGroup (BilinearSig G₁) where
  add a b := ⟨a.Λ + b.Λ, a.R + b.R, a.S + b.S⟩
  zero := ⟨0, 0, 0⟩
  neg a := ⟨-a.Λ, -a.R, -a.S⟩
  nsmul n a := ⟨n • a.Λ, n • a.R, n • a.S⟩
  zsmul z a := ⟨z • a.Λ, z • a.R, z • a.S⟩
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _

@[simp] theorem bilinearSig_zero_Λ {G₁ : Type*} [AddCommGroup G₁] :
    (0 : BilinearSig G₁).Λ = 0 := rfl

@[simp] theorem bilinearSig_zero_R {G₁ : Type*} [AddCommGroup G₁] :
    (0 : BilinearSig G₁).R = 0 := rfl

@[simp] theorem bilinearSig_zero_S {G₁ : Type*} [AddCommGroup G₁] :
    (0 : BilinearSig G₁).S = 0 := rfl

@[simp] theorem bilinearSig_add_Λ {G₁ : Type*} [AddCommGroup G₁] (a b : BilinearSig G₁) :
    (a + b).Λ = a.Λ + b.Λ := rfl

@[simp] theorem bilinearSig_add_R {G₁ : Type*} [AddCommGroup G₁] (a b : BilinearSig G₁) :
    (a + b).R = a.R + b.R := rfl

@[simp] theorem bilinearSig_add_S {G₁ : Type*} [AddCommGroup G₁] (a b : BilinearSig G₁) :
    (a + b).S = a.S + b.S := rfl

@[simp] theorem bilinearSig_sum_Λ {ι G₁ : Type*} [AddCommGroup G₁]
    (s : Finset ι) (f : ι → BilinearSig G₁) :
    (∑ i ∈ s, f i).Λ = ∑ i ∈ s, (f i).Λ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp] theorem bilinearSig_sum_R {ι G₁ : Type*} [AddCommGroup G₁]
    (s : Finset ι) (f : ι → BilinearSig G₁) :
    (∑ i ∈ s, f i).R = ∑ i ∈ s, (f i).R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp] theorem bilinearSig_sum_S {ι G₁ : Type*} [AddCommGroup G₁]
    (s : Finset ι) (f : ι → BilinearSig G₁) :
    (∑ i ∈ s, f i).S = ∑ i ∈ s, (f i).S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Public parameters `pp` of the bilinear MK-LHA scheme for dimension `d`. -/
@[ext]
structure BilinearPP (d : ℕ) (G₁ G₂ : Type*) where
  /-- Master verification element `V = z • g₂`. -/
  V : G₂
  /-- Public vector-commitment basis `h_j = a_j • g₁`. -/
  h : Fin d → G₁
  /-- First blinding generator in `G₁`: `u₁ = b • g₁`. -/
  u₁ : G₁
  /-- First blinding generator in `G₂`: `u₂ = b • g₂`. -/
  u₂ : G₂
  /-- Second blinding generator in `G₁`: `w₁ = c • g₁`. -/
  w₁ : G₁
  /-- Second blinding generator in `G₂`: `w₂ = c • g₂`. -/
  w₂ : G₂

/-- Master secret key held by the offline trusted setup (`main.tex:270`). -/
@[ext]
structure BilinearMSK (p d : ℕ) where
  /-- Nonzero master exponent `z ∈ (ZMod p)ˣ`. -/
  z : (ZMod p)ˣ
  /-- Secret vector-commitment exponents `a : Fin d → ZMod p`. -/
  a : Fin d → ZMod p

/-- Identity-specific client secret key `sk_id`. -/
@[ext]
structure BilinearSK (d : ℕ) (G₁ : Type*) where
  /-- Identity-binding signing element `τ_id = (z * α_id) • g₁`. -/
  idKey : G₁
  /-- Scaled basis elements `h*_j = (z * a_j) • g₁`. -/
  basisKey : Fin d → G₁

/-- Equivalence `BilinearSK d G₁ ≃ G₁ × (Fin d → G₁)`. -/
def bilinearSKEquiv (d : ℕ) (G₁ : Type*) : BilinearSK d G₁ ≃ G₁ × (Fin d → G₁) where
  toFun sk := (sk.idKey, sk.basisKey)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFiniteBilinearSK {d : ℕ} {G₁ : Type*} [Finite G₁] : Finite (BilinearSK d G₁) :=
  Finite.of_equiv _ (bilinearSKEquiv d G₁).symm

noncomputable instance instFintypeBilinearSK {d : ℕ} {G₁ : Type*} [Fintype G₁] :
    Fintype (BilinearSK d G₁) :=
  Fintype.ofEquiv _ (bilinearSKEquiv d G₁).symm

section BilinearConstruction

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ G_T : Type*}
  [AddCommGroup G₁] [Module (ZMod p) G₁]
  [AddCommGroup G₂] [Module (ZMod p) G₂]
  [AddCommGroup G_T] [Module (ZMod p) G_T]

private lemma smul_pair_gen_eq_zero_iff (bp : BilinearPairing p G₁ G₂ G_T) (x : ZMod p) :
    x • bp.pair bp.g₁ bp.g₂ = 0 ↔ x = 0 := by
  constructor
  · intro h
    rcases smul_eq_zero.mp h with rfl | hgen
    · rfl
    · exact absurd hgen bp.pair_gen_ne_zero
  · rintro rfl; simp

/-- Concrete Context-Hiding Identity-Based Multi-Key Linearly Homomorphic Authenticator over a
prime-order bilinear pairing `bp`, authenticating column vectors in `Fin d → ZMod p` with
constant-size 3-component authenticators `σ = (Λ, R, S)` (`main.tex:159-178`). -/
noncomputable def bilinearMKHomAuth [DecidableEq G_T]
    (bp : BilinearPairing p G₁ G₂ G_T) (Id : Type*) (d : ℕ) :
    MKHomAuth Id (Fin d → ZMod p) (BilinearPP d G₁ G₂) (BilinearMSK p d)
      (BilinearSK d G₁) G₁ (BilinearSig G₁) where
  setup :=
    (PMF.uniformOfFintype ((ZMod p)ˣ × (Fin d → ZMod p) × ZMod p × ZMod p)).map
      fun (t : (ZMod p)ˣ × (Fin d → ZMod p) × ZMod p × ZMod p) ↦
        (⟨(t.1 : ZMod p) • bp.g₂, fun j ↦ t.2.1 j • bp.g₁, t.2.2.1 • bp.g₁, t.2.2.1 • bp.g₂,
          t.2.2.2 • bp.g₁, t.2.2.2 • bp.g₂⟩, ⟨t.1, t.2.1⟩)
  keyGen := fun _pp msk _id ↦
    (PMF.uniformOfFintype (ZMod p)).map fun α ↦
      (⟨((msk.z : ZMod p) * α) • bp.g₁,
        fun j ↦ ((msk.z : ZMod p) * msk.a j) • bp.g₁⟩, α • bp.g₁)
  auth := fun pp sk x ↦
    (PMF.uniformOfFintype (ZMod p × ZMod p)).map fun rs ↦
      ⟨sk.idKey + (∑ j : Fin d, x j • sk.basisKey j) + rs.1 • pp.u₁ + rs.2 • pp.w₁,
        rs.1 • bp.g₁, rs.2 • bp.g₁⟩
  eval := fun _pp S σ ↦ ∑ u : S, σ u
  ver := fun pp S vk xAgg σ ↦
    decide (bp.pair σ.Λ bp.g₂ =
      bp.pair ((∑ u : S, vk u) + ∑ j : Fin d, xAgg j • pp.h j) pp.V +
        bp.pair σ.R pp.u₂ + bp.pair σ.S pp.w₂)

/-- Helper evaluating the pairing discrepancy of a bilinear verification check. -/
private lemma bilinear_ver_eq_decide [DecidableEq G_T]
    (bp : BilinearPairing p G₁ G₂ G_T) {Id : Type*} {d : ℕ}
    (z : (ZMod p)ˣ) (a : Fin d → ZMod p) (b c : ZMod p)
    (U : Finset Id) (S S' : Finset Id) (hS : S ⊆ U) (hS' : S' ⊆ U)
    (α : U → ZMod p) (x : U → Fin d → ZMod p)
    (rs : S' → ZMod p × ZMod p) (x' : Fin d → ZMod p) :
    let pp : BilinearPP d G₁ G₂ :=
      ⟨(z : ZMod p) • bp.g₂, fun j ↦ a j • bp.g₁, b • bp.g₁, b • bp.g₂, c • bp.g₁, c • bp.g₂⟩
    let vk : S → G₁ := fun u ↦ α ⟨u.1, hS u.2⟩ • bp.g₁
    let σ : S' → BilinearSig G₁ := fun u ↦
      ⟨((z : ZMod p) * α ⟨u.1, hS' u.2⟩) • bp.g₁ +
          (∑ j : Fin d, x ⟨u.1, hS' u.2⟩ j • (((z : ZMod p) * a j) • bp.g₁)) +
          (rs u).1 • pp.u₁ + (rs u).2 • pp.w₁,
        (rs u).1 • bp.g₁, (rs u).2 • bp.g₁⟩
    (bilinearMKHomAuth bp Id d).ver pp S vk x' ((bilinearMKHomAuth bp Id d).eval pp S' σ) =
      decide (((∑ u : S', α ⟨u.1, hS' u.2⟩) - (∑ u : S, α ⟨u.1, hS u.2⟩)) +
        ∑ j : Fin d, ((∑ u : S', x ⟨u.1, hS' u.2⟩ j) - x' j) * a j = 0) := by
  intro pp vk σ
  simp only [bilinearMKHomAuth, decide_eq_decide]
  have hΛ :
      bp.pair (∑ u : S', σ u).Λ bp.g₂ =
        ((z : ZMod p) * (∑ u : S', α ⟨u.1, hS' u.2⟩) +
          (z : ZMod p) * (∑ j : Fin d, (∑ u : S', x ⟨u.1, hS' u.2⟩ j) * a j) +
          (∑ u : S', (rs u).1) * b + (∑ u : S', (rs u).2) * c) • bp.pair bp.g₁ bp.g₂ := by
    simp only [bilinearSig_sum_Λ, σ, pp, map_sum, map_add, LinearMap.sum_apply,
      LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_smul]
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := (Finset.univ : Finset S')) (t := (Finset.univ : Finset (Fin d)))]
    simp only [← Finset.sum_smul, ← add_smul]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) rfl) rfl
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  have hRHS :
      bp.pair ((∑ u : S, vk u) + ∑ j : Fin d, x' j • pp.h j) pp.V +
          bp.pair (∑ u : S', σ u).R pp.u₂ + bp.pair (∑ u : S', σ u).S pp.w₂ =
        ((z : ZMod p) * (∑ u : S, α ⟨u.1, hS u.2⟩) +
          (z : ZMod p) * (∑ j : Fin d, x' j * a j) +
          (∑ u : S', (rs u).1) * b + (∑ u : S', (rs u).2) * c) • bp.pair bp.g₁ bp.g₂ := by
    simp only [bilinearSig_sum_R, bilinearSig_sum_S, vk, σ, pp, map_add, map_sum,
      LinearMap.add_apply, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_smul]
    simp only [← Finset.sum_smul, ← add_smul, smul_smul]
    congr 1
    have hmul : (z : ZMod p) * (∑ u : S, α ⟨u.1, hS u.2⟩ + ∑ j : Fin d, x' j * a j) =
        (z : ZMod p) * ∑ u : S, α ⟨u.1, hS u.2⟩ + (z : ZMod p) * ∑ j : Fin d, x' j * a j :=
      mul_add _ _ _
    rw [hmul, mul_comm b, mul_comm c]
  rw [hΛ, hRHS, ← sub_eq_zero, ← sub_smul, smul_pair_gen_eq_zero_iff]
  have hfactor :
      ((z : ZMod p) * ∑ u : S', α ⟨u.1, hS' u.2⟩ +
          (z : ZMod p) * ∑ j : Fin d, (∑ u : S', x ⟨u.1, hS' u.2⟩ j) * a j +
          (∑ u : S', (rs u).1) * b + (∑ u : S', (rs u).2) * c) -
        ((z : ZMod p) * ∑ u : S, α ⟨u.1, hS u.2⟩ +
          (z : ZMod p) * ∑ j : Fin d, x' j * a j +
          (∑ u : S', (rs u).1) * b + (∑ u : S', (rs u).2) * c) =
        (z : ZMod p) * (((∑ u : S', α ⟨u.1, hS' u.2⟩) - (∑ u : S, α ⟨u.1, hS u.2⟩)) +
          ∑ j : Fin d, ((∑ u : S', x ⟨u.1, hS' u.2⟩ j) - x' j) * a j) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hfactor, mul_eq_zero]
  simp [z.ne_zero]

/-- Unpack setup parameters and client key-generation witnesses from the support of
`bilinearMKHomAuth`. -/
private lemma bilinear_setup_keyGen_support [DecidableEq G_T]
    (bp : BilinearPairing p G₁ G₂ G_T) {Id : Type*} {d : ℕ}
    {q : BilinearPP d G₁ G₂ × BilinearMSK p d}
    (hq : q ∈ (bilinearMKHomAuth bp Id d).setup.support)
    {S : Finset Id} {keys : S → BilinearSK d G₁ × G₁}
    (hkeys : ∀ u : S, keys u ∈ ((bilinearMKHomAuth bp Id d).keyGen q.1 q.2 u.1).support) :
    ∃ (z : (ZMod p)ˣ) (a : Fin d → ZMod p) (b c : ZMod p) (α : S → ZMod p),
      q = (⟨(z : ZMod p) • bp.g₂, fun j ↦ a j • bp.g₁, b • bp.g₁, b • bp.g₂,
            c • bp.g₁, c • bp.g₂⟩, ⟨z, a⟩) ∧
      ∀ u : S, keys u = (⟨((z : ZMod p) * α u) • bp.g₁,
        fun j ↦ ((z : ZMod p) * a j) • bp.g₁⟩, α u • bp.g₁) := by
  classical
  simp only [bilinearMKHomAuth, PMF.mem_support_map_iff] at hq
  obtain ⟨⟨z, a, b, c⟩, _, hqeq⟩ := hq
  subst hqeq
  have hkeys' : ∀ u : S, ∃ α : ZMod p,
      keys u = (⟨((z : ZMod p) * α) • bp.g₁,
        fun j ↦ ((z : ZMod p) * a j) • bp.g₁⟩, α • bp.g₁) := by
    intro u
    have hu := hkeys u
    simp only [bilinearMKHomAuth, PMF.mem_support_map_iff] at hu
    obtain ⟨α, _, hα⟩ := hu
    exact ⟨α, hα.symm⟩
  choose α hα using hkeys'
  exact ⟨z, a, b, c, α, rfl, hα⟩

/-- **Exact Linearly Homomorphic Correctness**: `bilinearMKHomAuth` verifies every honestly
evaluated aggregate with probability `1` (`main.tex:161-163,175-177`). -/
theorem bilinearMKHomAuth_homomorphicCorrect [DecidableEq G_T]
    (bp : BilinearPairing p G₁ G₂ G_T) (Id : Type*) (d : ℕ) :
    (bilinearMKHomAuth bp Id d).HomomorphicCorrect := by
  classical
  intro q hq S keys hkeys x σ hσ
  obtain ⟨z, a, b, c, α, rfl, hα⟩ := bilinear_setup_keyGen_support bp hq hkeys
  have hσ' : ∀ u : S, ∃ rs : ZMod p × ZMod p,
      σ u = ⟨((z : ZMod p) * α u) • bp.g₁ +
          (∑ j : Fin d, x u j • (((z : ZMod p) * a j) • bp.g₁)) +
          rs.1 • (b • bp.g₁) + rs.2 • (c • bp.g₁),
        rs.1 • bp.g₁, rs.2 • bp.g₁⟩ := by
    intro u
    have hu := hσ u
    simp only [bilinearMKHomAuth, hα u, PMF.mem_support_map_iff] at hu
    obtain ⟨rs, _, hrs⟩ := hu
    exact ⟨rs, hrs.symm⟩
  choose rs hrs using hσ'
  have hvk : (fun u : S ↦ (keys u).2) = fun u : S ↦ α u • bp.g₁ := funext fun u ↦ by rw [hα u]
  have hσeq : σ = fun u : S ↦
      ⟨((z : ZMod p) * α u) • bp.g₁ +
          (∑ j : Fin d, x u j • (((z : ZMod p) * a j) • bp.g₁)) +
          (rs u).1 • (b • bp.g₁) + (rs u).2 • (c • bp.g₁),
        (rs u).1 • bp.g₁, (rs u).2 • bp.g₁⟩ := funext hrs
  rw [hvk, hσeq]
  have hmain := bilinear_ver_eq_decide bp z a b c S S S (Finset.Subset.refl S)
    (Finset.Subset.refl S) α x rs (∑ u : S, x u)
  simp only [Finset.sum_apply, sub_self, zero_mul, Finset.sum_const_zero, add_zero,
    decide_true] at hmain
  exact hmain

/-- **Exact Information-Theoretic Context-Hiding**: For `bilinearMKHomAuth`, the evaluated
authenticator distribution on any active set `S` is identical for any two message profiles
having the same sum (`main.tex:165,175`). -/
theorem bilinearMKHomAuth_perfectContextHiding [DecidableEq G_T] [Finite G₁]
    (bp : BilinearPairing p G₁ G₂ G_T) (Id : Type*) (d : ℕ) :
    (bilinearMKHomAuth bp Id d).PerfectContextHiding := by
  classical
  intro q hq S _hS keys hkeys x y hsum
  obtain ⟨z, a, b, c, α, rfl, hα⟩ := bilinear_setup_keyGen_support bp hq hkeys
  let pp : BilinearPP d G₁ G₂ :=
    ⟨(z : ZMod p) • bp.g₂, fun j ↦ a j • bp.g₁, b • bp.g₁, b • bp.g₂, c • bp.g₁, c • bp.g₂⟩
  have heval (w : S → Fin d → ZMod p) :
      (bilinearMKHomAuth bp Id d).evalAuthDist pp S (fun u ↦ (keys u).1) w =
        (PMF.uniformOfFintype (S → ZMod p × ZMod p)).map fun rs ↦
          ⟨(∑ u : S, ((z : ZMod p) * α u) • bp.g₁) +
              (∑ j : Fin d, (∑ u : S, w u j) • (((z : ZMod p) * a j) • bp.g₁)) +
              (∑ u : S, (rs u).1) • pp.u₁ + (∑ u : S, (rs u).2) • pp.w₁,
            (∑ u : S, (rs u).1) • bp.g₁, (∑ u : S, (rs u).2) • bp.g₁⟩ := by
    simp only [MKHomAuth.evalAuthDist, bilinearMKHomAuth]
    rw [PMF.pi_map, PMF.pi_uniformOfFintype, PMF.map_comp]
    congr 1
    funext rs
    ext
    · simp only [Function.comp_apply, bilinearSig_sum_Λ, hα, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := (Finset.univ : Finset S)) (t := (Finset.univ : Finset (Fin d)))]
      simp only [← Finset.sum_smul]
    · simp [bilinearSig_sum_R, Finset.sum_smul]
    · simp [bilinearSig_sum_S, Finset.sum_smul]
  change (bilinearMKHomAuth bp Id d).evalAuthDist pp S (fun u ↦ (keys u).1) x =
    (bilinearMKHomAuth bp Id d).evalAuthDist pp S (fun u ↦ (keys u).1) y
  rw [heval x, heval y]
  have hcol (j : Fin d) : ∑ u : S, x u j = ∑ u : S, y u j := by
    simpa [Finset.sum_apply] using congrFun hsum j
  simp_rw [hcol]

/-- Uniform sum lemma on a finite abelian group: summing independent uniform elements over a
nonempty finite index set yields a uniform element. -/
private lemma uniform_sum_eq_uniform {ι A : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [AddCommGroup A] [Fintype A] :
    (PMF.uniformOfFintype (ι → A)).map (fun f ↦ ∑ i : ι, f i) = PMF.uniformOfFintype A := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmap : (PMF.uniformOfFintype (ι → A)).map (fun f ↦ ∑ i : ι, f i) =
      (PMF.uniformOfFintype (ι → A)).bind fun f ↦ PMF.pure (∑ i : ι, f i) := rfl
  rw [hmap, PMF.bind_uniformOfFintype_update i₀]
  have hinner (f : ι → A) :
      (PMF.uniformOfFintype A).bind (fun v ↦ PMF.pure (∑ i : ι, Function.update f i₀ v i)) =
        PMF.uniformOfFintype A := by
    let c := ∑ i ∈ Finset.univ.erase i₀, f i
    let e : A ≃ A := Equiv.addRight c
    have hfun : (fun v ↦ ∑ i : ι, Function.update f i₀ v i) = ⇑e := by
      funext v
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
      have herase : ∑ i ∈ Finset.univ.erase i₀, Function.update f i₀ v i = c := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        exact Function.update_of_ne (Finset.mem_erase.mp hi).1 v f
      rw [herase]; rfl
    change (PMF.uniformOfFintype A).map (fun v ↦ ∑ i : ι, Function.update f i₀ v i) = _
    rw [hfun]
    exact PMF.uniformOfFintype_map_equiv e
  have hcomm :
      (PMF.uniformOfFintype A).bind (fun v ↦
        (PMF.uniformOfFintype (ι → A)).bind fun f ↦
          PMF.pure (∑ i : ι, Function.update f i₀ v i)) =
      (PMF.uniformOfFintype (ι → A)).bind fun f ↦
        (PMF.uniformOfFintype A).bind fun v ↦
          PMF.pure (∑ i : ι, Function.update f i₀ v i) := PMF.bind_comm _ _ _
  rw [hcomm]
  simp_rw [hinner]
  exact PMF.bind_const _ _

/-- **Fresh-Authenticator Simulator for Evaluated Signatures**: On any nonempty `S`, the evaluated
authenticator distribution of `bilinearMKHomAuth` equals a fresh single randomized signature on
the aggregate `∑ u : S, x u` under the combined identity key `∑ u : S, (keys u).1.idKey`. -/
theorem bilinearMKHomAuth_evalAuthDist_eq_sim [DecidableEq G_T] [Finite G₁]
    (bp : BilinearPairing p G₁ G₂ G_T) (Id : Type*) (d : ℕ)
    {q : BilinearPP d G₁ G₂ × BilinearMSK p d}
    (hq : q ∈ (bilinearMKHomAuth bp Id d).setup.support)
    (S : Finset Id) (hS : S.Nonempty)
    (keys : S → BilinearSK d G₁ × G₁)
    (hkeys : ∀ u : S, keys u ∈ ((bilinearMKHomAuth bp Id d).keyGen q.1 q.2 u.1).support)
    (x : S → Fin d → ZMod p) :
    (bilinearMKHomAuth bp Id d).evalAuthDist q.1 S (fun u ↦ (keys u).1) x =
      (PMF.uniformOfFintype (ZMod p × ZMod p)).map fun rs ↦
        ⟨(∑ u : S, (keys u).1.idKey) +
            (∑ j : Fin d, (∑ u : S, x u j) • (((q.2.z : ZMod p) * q.2.a j) • bp.g₁)) +
            rs.1 • q.1.u₁ + rs.2 • q.1.w₁,
          rs.1 • bp.g₁, rs.2 • bp.g₁⟩ := by
  classical
  have : Nonempty S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  obtain ⟨z, a, b, c, α, rfl, hα⟩ := bilinear_setup_keyGen_support bp hq hkeys
  let f : ZMod p × ZMod p → BilinearSig G₁ := fun rs ↦
    ⟨(∑ u : S, (keys u).1.idKey) +
        (∑ j : Fin d, (∑ u : S, x u j) • (((z : ZMod p) * a j) • bp.g₁)) +
        rs.1 • (b • bp.g₁) + rs.2 • (c • bp.g₁),
      rs.1 • bp.g₁, rs.2 • bp.g₁⟩
  have hcomp :
      (bilinearMKHomAuth bp Id d).evalAuthDist
          ⟨(z : ZMod p) • bp.g₂, fun j ↦ a j • bp.g₁, b • bp.g₁, b • bp.g₂,
            c • bp.g₁, c • bp.g₂⟩ S (fun u ↦ (keys u).1) x =
        ((PMF.uniformOfFintype (S → ZMod p × ZMod p)).map (fun rs ↦ ∑ u : S, rs u)).map f := by
    simp only [MKHomAuth.evalAuthDist, bilinearMKHomAuth]
    rw [PMF.pi_map, PMF.pi_uniformOfFintype, PMF.map_comp, PMF.map_comp]
    congr 1
    funext rs
    ext
    · simp only [Function.comp_apply, f, bilinearSig_sum_Λ, hα, Finset.sum_add_distrib,
        Prod.fst_sum, Prod.snd_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset S)) (t := (Finset.univ : Finset (Fin d)))]
      simp only [← Finset.sum_smul]
    · simp [f, bilinearSig_sum_R, Prod.fst_sum, Finset.sum_smul]
    · simp [f, bilinearSig_sum_S, Prod.snd_sum, Finset.sum_smul]
  rw [hcomp, uniform_sum_eq_uniform]

/-- Linear-equation probability in `ZMod p`: for `c ≠ 0` and any `t`, `c * v + t = 0` holds
with probability `(p : ℝ≥0∞)⁻¹` under uniform `v : ZMod p`. -/
private lemma uniform_zmod_linear_eq_zero (c t : ZMod p) (hc : c ≠ 0) :
    ((PMF.uniformOfFintype (ZMod p)).map fun v ↦ decide (c * v + t = 0)) true =
      (p : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply, tsum_eq_single (-t * c⁻¹)]
  · have heq : c * (-t * c⁻¹) + t = 0 := by
      rw [mul_comm (-t) c⁻¹, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, neg_add_cancel]
    rw [heq]
    simp
  · intro v hv
    have hne : true ≠ decide (c * v + t = 0) := fun hdec ↦ hv <| by
      have h0 : c * v + t = 0 := of_decide_eq_true hdec.symm
      have hcv : c * v = -t := eq_neg_of_add_eq_zero_left h0
      calc
        v = c⁻¹ * (c * v) := by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        _ = c⁻¹ * (-t) := by rw [hcv]
        _ = -t * c⁻¹ := mul_comm _ _
    simp [hne]

/-- Tampering experiment for `bilinearMKHomAuth`: clients in `U` generate keys, authenticators
are evaluated over `S' ⊆ U`, and verification checks `x'` against the bulletin-board set
`S ⊆ U`. Models additive tampering, replacement, unauthorized signer injection, and client
omission (`main.tex:94,352-355`). -/
noncomputable def bilinearTamperGame [DecidableEq G_T] [Finite G₁]
    (bp : BilinearPairing p G₁ G₂ G_T) {Id : Type*} (d : ℕ)
    (U S S' : Finset Id) (hS : S ⊆ U) (hS' : S' ⊆ U)
    (x : U → Fin d → ZMod p) (x' : Fin d → ZMod p) : Game :=
  let scheme := bilinearMKHomAuth bp Id d
  scheme.setup.bind fun q ↦
    (PMF.pi fun u : U ↦ scheme.keyGen q.1 q.2 u.1).bind fun keys ↦
      (PMF.pi fun u : S' ↦
        scheme.auth q.1 (keys ⟨u.1, hS' u.2⟩).1 (x ⟨u.1, hS' u.2⟩)).map fun σ ↦
        scheme.ver q.1 S (fun u ↦ (keys ⟨u.1, hS u.2⟩).2) x' (scheme.eval q.1 S' σ)

/-- **Unified Tampering, Injection, and Omission Soundness (`main.tex:94,352-355`)**:
Whenever the aggregator either evaluates over a mismatched client set `S' ≠ S` (omitting honest
clients or injecting unauthorized signers) or modifies the aggregate vector `x' ≠ ∑ u ∈ S, x u`,
verification in `bilinearMKHomAuth` succeeds with exact probability `1 / p`. -/
theorem bilinearMKHomAuth_tamper_prob [DecidableEq G_T] [Finite G₁]
    (bp : BilinearPairing p G₁ G₂ G_T) {Id : Type*} (d : ℕ)
    (U S S' : Finset Id) (hS : S ⊆ U) (hS' : S' ⊆ U)
    (x : U → Fin d → ZMod p) (x' : Fin d → ZMod p)
    (hbad : S' ≠ S ∨ x' ≠ ∑ u : S, x ⟨u.1, hS u.2⟩) :
    Game.succProbability (bilinearTamperGame bp d U S S' hS hS' x x') = (p : ℝ≥0)⁻¹ := by
  classical
  have htrue :
      bilinearTamperGame bp d U S S' hS hS' x x' true = (p : ℝ≥0∞)⁻¹ := by
    let pred (a : Fin d → ZMod p) (α : U → ZMod p) : Bool :=
      decide (((∑ u : S', α ⟨u.1, hS' u.2⟩) - (∑ u : S, α ⟨u.1, hS u.2⟩)) +
        ∑ j : Fin d, ((∑ u : S', x ⟨u.1, hS' u.2⟩ j) - x' j) * a j = 0)
    have hreduce :
        bilinearTamperGame bp d U S S' hS hS' x x' =
          (PMF.uniformOfFintype (Fin d → ZMod p)).bind fun a ↦
            (PMF.uniformOfFintype (U → ZMod p)).map fun α ↦ pred a α := by
      let mkPP (t : (ZMod p)ˣ × (Fin d → ZMod p) × ZMod p × ZMod p) : BilinearPP d G₁ G₂ :=
        ⟨(t.1 : ZMod p) • bp.g₂, fun j ↦ t.2.1 j • bp.g₁, t.2.2.1 • bp.g₁,
          t.2.2.1 • bp.g₂, t.2.2.2 • bp.g₁, t.2.2.2 • bp.g₂⟩
      let mkKey (t : (ZMod p)ˣ × (Fin d → ZMod p) × ZMod p × ZMod p) (α : ZMod p) :
          BilinearSK d G₁ × G₁ :=
        (⟨((t.1 : ZMod p) * α) • bp.g₁,
          fun j ↦ ((t.1 : ZMod p) * t.2.1 j) • bp.g₁⟩, α • bp.g₁)
      let mkSig (t : (ZMod p)ˣ × (Fin d → ZMod p) × ZMod p × ZMod p)
          (sk : BilinearSK d G₁) (v : Fin d → ZMod p) (rs : ZMod p × ZMod p) :
          BilinearSig G₁ :=
        ⟨sk.idKey + (∑ j : Fin d, v j • sk.basisKey j) +
            rs.1 • (t.2.2.1 • bp.g₁) + rs.2 • (t.2.2.2 • bp.g₁),
          rs.1 • bp.g₁, rs.2 • bp.g₁⟩
      have hstart :
          bilinearTamperGame bp d U S S' hS hS' x x' =
            (PMF.uniformOfFintype ((ZMod p)ˣ × (Fin d → ZMod p) × ZMod p × ZMod p)).bind fun t ↦
              (PMF.pi fun _ : U ↦ (PMF.uniformOfFintype (ZMod p)).map (mkKey t)).bind fun keys ↦
                (PMF.pi fun u : S' ↦
                  (PMF.uniformOfFintype (ZMod p × ZMod p)).map
                    (mkSig t (keys ⟨u.1, hS' u.2⟩).1 (x ⟨u.1, hS' u.2⟩))).map fun σ ↦
                  (bilinearMKHomAuth bp Id d).ver (mkPP t) S (fun u ↦ (keys ⟨u.1, hS u.2⟩).2) x'
                    ((bilinearMKHomAuth bp Id d).eval (mkPP t) S' σ) := by
        simp only [bilinearTamperGame, bilinearMKHomAuth]
        rw [PMF.bind_map]
        rfl
      rw [hstart]
      have hinner (t : (ZMod p)ˣ × (Fin d → ZMod p) × ZMod p × ZMod p) :
          ((PMF.pi fun _ : U ↦ (PMF.uniformOfFintype (ZMod p)).map (mkKey t)).bind fun keys ↦
            (PMF.pi fun u : S' ↦
              (PMF.uniformOfFintype (ZMod p × ZMod p)).map
                (mkSig t (keys ⟨u.1, hS' u.2⟩).1 (x ⟨u.1, hS' u.2⟩))).map fun σ ↦
              (bilinearMKHomAuth bp Id d).ver (mkPP t) S (fun u ↦ (keys ⟨u.1, hS u.2⟩).2) x'
                ((bilinearMKHomAuth bp Id d).eval (mkPP t) S' σ)) =
            (PMF.uniformOfFintype (U → ZMod p)).map fun α ↦ pred t.2.1 α := by
        rw [PMF.pi_map, PMF.pi_uniformOfFintype, PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun α ↦ ?_)
        change ((PMF.pi fun u : S' ↦
            (PMF.uniformOfFintype (ZMod p × ZMod p)).map
              (mkSig t (mkKey t (α ⟨u.1, hS' u.2⟩)).1 (x ⟨u.1, hS' u.2⟩))).map fun σ ↦
            (bilinearMKHomAuth bp Id d).ver (mkPP t) S
              (fun u ↦ (mkKey t (α ⟨u.1, hS u.2⟩)).2) x'
              ((bilinearMKHomAuth bp Id d).eval (mkPP t) S' σ)) = PMF.pure (pred t.2.1 α)
        rw [PMF.pi_map, PMF.pi_uniformOfFintype, PMF.map_comp]
        have hconst :
            ((fun σ ↦ (bilinearMKHomAuth bp Id d).ver (mkPP t) S
                (fun u ↦ (mkKey t (α ⟨u.1, hS u.2⟩)).2) x'
                ((bilinearMKHomAuth bp Id d).eval (mkPP t) S' σ)) ∘
              fun (rs : S' → ZMod p × ZMod p) (u : S') ↦
                mkSig t (mkKey t (α ⟨u.1, hS' u.2⟩)).1 (x ⟨u.1, hS' u.2⟩) (rs u)) =
            fun _ ↦ pred t.2.1 α := funext fun rs ↦
          bilinear_ver_eq_decide bp t.1 t.2.1 t.2.2.1 t.2.2.2 U S S' hS hS' α x rs x'
        rw [hconst]
        exact PMF.map_const _ _
      refine (congrArg (PMF.bind _) (funext hinner)).trans ?_
      let proj : ((ZMod p)ˣ × (Fin d → ZMod p) × ZMod p × ZMod p) → (Fin d → ZMod p) :=
        fun t ↦ t.2.1
      have hproj :
          (PMF.uniformOfFintype ((ZMod p)ˣ × (Fin d → ZMod p) × ZMod p × ZMod p)).map proj =
            PMF.uniformOfFintype (Fin d → ZMod p) := by
        rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
        have h1 (z : (ZMod p)ˣ) :
            ((PMF.uniformOfFintype ((Fin d → ZMod p) × ZMod p × ZMod p)).map fun b ↦
              (z, b)).map proj = PMF.uniformOfFintype (Fin d → ZMod p) := by
          rw [PMF.map_comp, ← PMF.uniformOfFintype_prod, PMF.map_bind]
          have h2 (a : Fin d → ZMod p) :
              ((PMF.uniformOfFintype (ZMod p × ZMod p)).map fun bc ↦ (a, bc)).map
                (proj ∘ fun b ↦ (z, b)) = PMF.pure a := by
            rw [PMF.map_comp]
            exact PMF.map_const _ _
          simp_rw [h2]
          exact PMF.bind_pure _
        simp_rw [h1]
        exact PMF.bind_const _ _
      rw [← hproj, PMF.bind_map]
      rfl
    rw [hreduce]
    have hcaseNeS (hneS : S' ≠ S) :
        ((PMF.uniformOfFintype (Fin d → ZMod p)).bind fun a ↦
          (PMF.uniformOfFintype (U → ZMod p)).map fun α ↦ pred a α) true = (p : ℝ≥0∞)⁻¹ := by
      have hsymm : ∃ u₀ ∈ U, (u₀ ∈ S' ∧ u₀ ∉ S) ∨ (u₀ ∈ S ∧ u₀ ∉ S') := by
        by_contra hall
        push Not at hall
        apply hneS
        ext u
        exact ⟨fun hu ↦ (hall u (hS' hu)).1 hu, fun hu ↦ (hall u (hS hu)).2 hu⟩
      obtain ⟨u₀, hu₀U, hcase⟩ := hsymm
      let u₀' : U := ⟨u₀, hu₀U⟩
      refine PMF.bind_apply_of_forall _ fun a ↦ ?_
      change ((PMF.uniformOfFintype (U → ZMod p)).bind fun α ↦ PMF.pure (pred a α)) true = _
      rw [PMF.bind_uniformOfFintype_update u₀', PMF.bind_comm]
      refine PMF.bind_apply_of_forall _ fun α ↦ ?_
      let coeff (u : U) : ZMod p :=
        (if u.1 ∈ S' then 1 else 0) - (if u.1 ∈ S then 1 else 0)
      have hsum_coeff (β : U → ZMod p) :
          (∑ u : S', β ⟨u.1, hS' u.2⟩) - (∑ u : S, β ⟨u.1, hS u.2⟩) =
            ∑ u : U, coeff u * β u := by
        have h1 : ∑ u : S', β ⟨u.1, hS' u.2⟩ =
            ∑ u : U, (if u.1 ∈ S' then (1 : ZMod p) else 0) * β u := by
          simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
          refine Finset.sum_bij (fun (u : S') _ ↦ (⟨u.1, hS' u.2⟩ : U))
            (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
            (fun a _ b _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
            (fun u hu ↦ ⟨⟨u.1, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        have h2 : ∑ u : S, β ⟨u.1, hS u.2⟩ =
            ∑ u : U, (if u.1 ∈ S then (1 : ZMod p) else 0) * β u := by
          simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
          refine Finset.sum_bij (fun (u : S) _ ↦ (⟨u.1, hS u.2⟩ : U))
            (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
            (fun a _ b _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
            (fun u hu ↦ ⟨⟨u.1, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [h1, h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ by simp [coeff, sub_mul]
      have hcne : coeff u₀' ≠ 0 := by
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [coeff, u₀', h1, h2]
      have hpred (v : ZMod p) :
          pred a (Function.update α u₀' v) =
            decide (coeff u₀' * v +
              ((∑ u ∈ Finset.univ.erase u₀', coeff u * α u) +
                ∑ j : Fin d, ((∑ u : S', x ⟨u.1, hS' u.2⟩ j) - x' j) * a j) = 0) := by
        simp only [pred, hsum_coeff]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀'), Function.update_self]
        have herase :
            ∑ u ∈ Finset.univ.erase u₀', coeff u * Function.update α u₀' v u =
              ∑ u ∈ Finset.univ.erase u₀', coeff u * α u :=
          Finset.sum_congr rfl fun u hu ↦ by
            rw [Function.update_of_ne (Finset.mem_erase.mp hu).1]
        rw [herase, add_assoc]
      simp_rw [hpred]
      exact uniform_zmod_linear_eq_zero _ _ hcne
    by_cases hEqS : S' = S
    · subst hEqS
      have hneX : x' ≠ ∑ u : S', x ⟨u.1, hS' u.2⟩ := by
        rcases hbad with hne | hne
        · exact absurd rfl hne
        · exact hne
      have hdiff : ∃ j₀ : Fin d, (∑ u : S', x ⟨u.1, hS' u.2⟩ j₀) - x' j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hneX
        funext j
        rw [Finset.sum_apply]
        exact (sub_eq_zero.mp (hall j)).symm
      obtain ⟨j₀, hj₀⟩ := hdiff
      rw [PMF.bind_uniformOfFintype_update j₀, PMF.bind_comm]
      refine PMF.bind_apply_of_forall _ fun a ↦ ?_
      have hdrop :
          ((PMF.uniformOfFintype (ZMod p)).bind fun v ↦
            (PMF.uniformOfFintype (U → ZMod p)).map fun α ↦
              pred (Function.update a j₀ v) α) =
            (PMF.uniformOfFintype (ZMod p)).map fun v ↦
              decide (((∑ u : S', x ⟨u.1, hS' u.2⟩ j₀) - x' j₀) * v +
                ∑ j ∈ Finset.univ.erase j₀,
                  ((∑ u : S', x ⟨u.1, hS' u.2⟩ j) - x' j) * a j = 0) := by
        have hinner (v : ZMod p) :
            ((PMF.uniformOfFintype (U → ZMod p)).map fun α ↦
              pred (Function.update a j₀ v) α) =
            PMF.pure (decide (((∑ u : S', x ⟨u.1, hS' u.2⟩ j₀) - x' j₀) * v +
              ∑ j ∈ Finset.univ.erase j₀,
                ((∑ u : S', x ⟨u.1, hS' u.2⟩ j) - x' j) * a j = 0)) := by
          have hpt : ∀ α : U → ZMod p,
              pred (Function.update a j₀ v) α =
                decide (((∑ u : S', x ⟨u.1, hS' u.2⟩ j₀) - x' j₀) * v +
                  ∑ j ∈ Finset.univ.erase j₀,
                    ((∑ u : S', x ⟨u.1, hS' u.2⟩ j) - x' j) * a j = 0) := by
            intro α
            simp only [pred, sub_self, zero_add]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
              Function.update_self]
            have herase :
                ∑ j ∈ Finset.univ.erase j₀,
                    ((∑ u : S', x ⟨u.1, hS' u.2⟩ j) - x' j) * Function.update a j₀ v j =
                  ∑ j ∈ Finset.univ.erase j₀,
                    ((∑ u : S', x ⟨u.1, hS' u.2⟩ j) - x' j) * a j :=
              Finset.sum_congr rfl fun j hj ↦ by
                rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
            rw [herase]
          simp_rw [hpt]
          exact PMF.map_const _ _
        simp_rw [hinner]
        rfl
      rw [hdrop]
      exact uniform_zmod_linear_eq_zero _ _ hj₀
    · exact hcaseNeS hEqS
  rw [Game.succProbability, htrue, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- Exact singleton false-acceptance probability of `bilinearMKHomAuth` for distinct vectors. -/
theorem bilinearMKHomAuth_singletonVerifyGame_prob [DecidableEq G_T] [Finite G₁]
    (bp : BilinearPairing p G₁ G₂ G_T) {Id : Type*} (d : ℕ)
    (u : Id) (xClaim xReal : Fin d → ZMod p) (hne : xClaim ≠ xReal) :
    Game.succProbability
      ((bilinearMKHomAuth bp Id d).singletonVerifyGame u xClaim xReal) = (p : ℝ≥0)⁻¹ := by
  classical
  have heq :
      (bilinearMKHomAuth bp Id d).singletonVerifyGame u xClaim xReal =
        bilinearTamperGame bp d {u} {u} {u} (Finset.Subset.refl _) (Finset.Subset.refl _)
          (fun _ ↦ xReal) xClaim := by
    simp only [MKHomAuth.singletonVerifyGame, bilinearTamperGame]
    refine congrArg (PMF.bind _) (funext fun q ↦ ?_)
    let u₀ : ({u} : Finset Id) := ⟨u, Finset.mem_singleton_self u⟩
    have hkeyPi :
        (PMF.pi fun v : ({u} : Finset Id) ↦
          (bilinearMKHomAuth bp Id d).keyGen q.1 q.2 v.1) =
        ((bilinearMKHomAuth bp Id d).keyGen q.1 q.2 u).map (fun kv _ ↦ kv) := by
      ext f
      rw [PMF.pi_apply, PMF.map_apply, Finset.prod_eq_single u₀]
      · rw [tsum_eq_single (f u₀)]
        · have hf : f = fun _ ↦ f u₀ :=
            funext fun v ↦ congrArg f (Subtype.ext (Finset.mem_singleton.mp v.2))
          rw [eq_true hf, ite_true]
        · intro kv hkv
          have hne : f ≠ fun _ ↦ kv := fun hfun ↦ hkv (congrFun hfun u₀).symm
          simp [hne]
      · intro v _ hv
        exact absurd (Subtype.ext (Finset.mem_singleton.mp v.2)) hv
      · intro hu₀; exact absurd (Finset.mem_univ u₀) hu₀
    rw [hkeyPi, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun kv ↦ ?_)
    have hauthPi :
        (PMF.pi fun _ : ({u} : Finset Id) ↦
          (bilinearMKHomAuth bp Id d).auth q.1 kv.1 xReal) =
        ((bilinearMKHomAuth bp Id d).auth q.1 kv.1 xReal).map (fun σ _ ↦ σ) := by
      ext f
      rw [PMF.pi_apply, PMF.map_apply, Finset.prod_eq_single u₀]
      · rw [tsum_eq_single (f u₀)]
        · have hf : f = fun _ ↦ f u₀ :=
            funext fun v ↦ congrArg f (Subtype.ext (Finset.mem_singleton.mp v.2))
          rw [eq_true hf, ite_true]
        · intro σ hσ
          have hne : f ≠ fun _ ↦ σ := fun hfun ↦ hσ (congrFun hfun u₀).symm
          simp [hne]
      · intro v _ hv
        exact absurd (Subtype.ext (Finset.mem_singleton.mp v.2)) hv
      · intro hu₀; exact absurd (Finset.mem_univ u₀) hu₀
    rw [Function.comp_apply, hauthPi, PMF.map_comp]
    rfl
  rw [heq]
  exact bilinearMKHomAuth_tamper_prob bp d {u} {u} {u} (Finset.Subset.refl _)
    (Finset.Subset.refl _) (fun _ ↦ xReal) xClaim (Or.inr (by simpa using hne))

/-- `bilinearMKHomAuth` satisfies `SingletonSound (p : ℝ≥0)⁻¹`. -/
theorem bilinearMKHomAuth_singletonSound [DecidableEq G_T] [Finite G₁]
    (bp : BilinearPairing p G₁ G₂ G_T) {Id : Type*} (d : ℕ) :
    (bilinearMKHomAuth bp Id d).SingletonSound (p : ℝ≥0)⁻¹ := by
  intro u xClaim xReal hne
  exact le_of_eq (bilinearMKHomAuth_singletonVerifyGame_prob bp d u xClaim xReal hne)

end BilinearConstruction

end BilinearInstantiation

end Papers.arxiv_2509_05162
