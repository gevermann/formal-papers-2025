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

public import Papers.arxiv_2512_18025.CircuitComp
public import Papers.arxiv_2512_18025.ReedSolomonSKA

/-!
# Computational Security of Public-Key Reed–Solomon Key Agreement (Lemma 1)

Formalizes the public-key cryptography (PKC) variant of Algorithm 1 and
Lemma 1 of `arXiv:2512.18025v1` (`main.tex:241–243, 270, 272–279`): `PKCViewBit`, `pkcViewPack`,
`pkcRSSKAViewPMF`, hybrid sequence `pkcHybridViewPMF`, computational view indistinguishability
(`lemma1_pkcRSSKA_computationallyIndistinguishable`), `|F m|⁻¹ + negl m` PPT secret-recovery
bound (`lemma1_pkcRSSKA_secret_recovery_advantage`), and `ZMod 5` witnesses.

## Formalization Notes
None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open BooleanCircuit Computability

namespace Papers.arxiv_2512_18025

/-! ### 1. Bit-Packed PKC Multi-Share Public View -/

section PKCView

/-- Bit-packed index type for the eavesdropper's public view in the PKC-based multi-share
Reed–Solomon SKA scheme (`main.tex:241–243, 272–279`). -/
def PKCViewBit (V : Type*) (nRS u : ℕ) (pke : PKEScheme) (J : Finset (Fin nRS)) (m : ℕ) :
    Type _ :=
  (V × Fin (pke.pkLen m)) ⊕ ((V × Fin u) × Fin (pke.ctLen m)) ⊕ (↥J × Fin (pke.msgLen m))

/-- Definitional unfolding of `PKCViewBit`. -/
theorem pkcViewBit_def (V : Type*) (nRS u : ℕ) (pke : PKEScheme) (J : Finset (Fin nRS)) (m : ℕ) :
    PKCViewBit V nRS u pke J m = ((V × Fin (pke.pkLen m)) ⊕
      ((V × Fin u) × Fin (pke.ctLen m)) ⊕ (↥J × Fin (pke.msgLen m))) := by rfl

/-- Canonical equivalence between `PKCViewBit V nRS u pke J m` and its sum representation. -/
def pkcViewBitEquiv (V : Type*) (nRS u : ℕ) (pke : PKEScheme) (J : Finset (Fin nRS)) (m : ℕ) :
    PKCViewBit V nRS u pke J m ≃ (V × Fin (pke.pkLen m)) ⊕
      ((V × Fin u) × Fin (pke.ctLen m)) ⊕ (↥J × Fin (pke.msgLen m)) := Equiv.refl _

/-- Finite enumeration instance for `PKCViewBit V nRS u pke J m`. -/
instance instFintypePKCViewBit {V : Type*} [Fintype V] {nRS u : ℕ} {pke : PKEScheme}
    {J : Finset (Fin nRS)} {m : ℕ} : Fintype (PKCViewBit V nRS u pke J m) :=
  Fintype.ofEquiv _ (pkcViewBitEquiv V nRS u pke J m).symm

/-- Decidable equality instance for `PKCViewBit V nRS u pke J m`. -/
instance instDecidableEqPKCViewBit {V : Type*} [DecidableEq V] {nRS u : ℕ} {pke : PKEScheme}
    {J : Finset (Fin nRS)} {m : ℕ} : DecidableEq (PKCViewBit V nRS u pke J m) :=
  Equiv.decidableEq (pkcViewBitEquiv V nRS u pke J m)

/-- Packs terminal public keys `pk`, encrypted shares `ct`, and public RS shares `pubShares`
into a bit vector indexed by `PKCViewBit V nRS u pke J m`. -/
def pkcViewPack {V : Type*} {nRS u : ℕ} {pke : PKEScheme} {J : Finset (Fin nRS)} {m : ℕ}
    (pk : V → Fin (pke.pkLen m) → Bool) (ct : V → Fin u → Fin (pke.ctLen m) → Bool)
    (pubShares : ↥J → Fin (pke.msgLen m) → Bool) : PKCViewBit V nRS u pke J m → Bool := fun x ↦
  match pkcViewBitEquiv V nRS u pke J m x with
  | .inl (i, b) => pk i b
  | .inr (.inl ((i, r), b)) => ct i r b
  | .inr (.inr (j, b)) => pubShares j b

/-- Definitional unfolding of `pkcViewPack`. -/
theorem pkcViewPack_def {V : Type*} {nRS u : ℕ} {pke : PKEScheme} {J : Finset (Fin nRS)}
    {m : ℕ} (pk : V → Fin (pke.pkLen m) → Bool) (ct : V → Fin u → Fin (pke.ctLen m) → Bool)
    (pubShares : ↥J → Fin (pke.msgLen m) → Bool) :
    pkcViewPack pk ct pubShares = fun x ↦ match pkcViewBitEquiv V nRS u pke J m x with
      | .inl (i, b) => pk i b | .inr (.inl ((i, r), b)) => ct i r b
      | .inr (.inr (j, b)) => pubShares j b := by rfl

/-- Reading a public-key bit from `pkcViewPack`. -/
@[simp] theorem pkcViewPack_symm_pk {V : Type*} {nRS u : ℕ} {pke : PKEScheme}
    {J : Finset (Fin nRS)} {m : ℕ} (pk : V → Fin (pke.pkLen m) → Bool)
    (ct : V → Fin u → Fin (pke.ctLen m) → Bool) (pubShares : ↥J → Fin (pke.msgLen m) → Bool)
    (i : V) (b : Fin (pke.pkLen m)) :
    pkcViewPack pk ct pubShares ((pkcViewBitEquiv V nRS u pke J m).symm (.inl (i, b))) =
      pk i b := by simp [pkcViewPack_def]

/-- Reading a ciphertext bit from `pkcViewPack`. -/
@[simp] theorem pkcViewPack_symm_ct {V : Type*} {nRS u : ℕ} {pke : PKEScheme}
    {J : Finset (Fin nRS)} {m : ℕ} (pk : V → Fin (pke.pkLen m) → Bool)
    (ct : V → Fin u → Fin (pke.ctLen m) → Bool) (pubShares : ↥J → Fin (pke.msgLen m) → Bool)
    (i : V) (r : Fin u) (b : Fin (pke.ctLen m)) :
    pkcViewPack pk ct pubShares ((pkcViewBitEquiv V nRS u pke J m).symm (.inr (.inl ((i, r), b)))) =
      ct i r b := by simp [pkcViewPack_def]

/-- Reading a public RS share bit from `pkcViewPack`. -/
@[simp] theorem pkcViewPack_symm_pub {V : Type*} {nRS u : ℕ} {pke : PKEScheme}
    {J : Finset (Fin nRS)} {m : ℕ} (pk : V → Fin (pke.pkLen m) → Bool)
    (ct : V → Fin u → Fin (pke.ctLen m) → Bool) (pubShares : ↥J → Fin (pke.msgLen m) → Bool)
    (j : ↥J) (b : Fin (pke.msgLen m)) :
    pkcViewPack pk ct pubShares ((pkcViewBitEquiv V nRS u pke J m).symm (.inr (.inr (j, b)))) =
      pubShares j b := by simp [pkcViewPack_def]

end PKCView

/-! ### 2. PKC View Distribution, Hybrids, and Endpoint Identities -/

section Hybrids

variable {V : Type*} [Fintype V] {F : ℕ → Type*} [∀ m, Field (F m)] [∀ m, Fintype (F m)]
  {nRS k u : ℕ}

/-- Public view distribution in the PKC-based multi-share Reed–Solomon SKA scheme (`Algorithm 1`,
`main.tex:241–243, 272–279`). -/
def pkcRSSKAViewPMF (pke : PKEScheme) (S : ∀ m, RSEncoding (F m) nRS k)
    (shareIdx : V → Fin u → Fin nRS) (J : Finset (Fin nRS))
    (toMsg : ∀ m, F m → (Fin (pke.msgLen m) → Bool))
    (s : ∀ m, F m) (m : ℕ) : PMF (PKCViewBit V nRS u pke J m → Bool) :=
  (PMF.uniformFintype (Fin (k - 1) → F m)).bind fun a ↦
    (PMF.pi (fun _ : V ↦ pke.pubKeyPMF m)).bind fun pk ↦
      (PMF.pi (fun p : V × Fin u ↦
        pke.encPMF m (pk p.1) (toMsg m ((S m).encode (s m) a (shareIdx p.1 p.2))))).map fun ct ↦
          pkcViewPack pk (fun i r ↦ ct (i, r)) (fun j ↦ toMsg m ((S m).encode (s m) a j.1))

/-- Definitional unfolding of `pkcRSSKAViewPMF`. -/
theorem pkcRSSKAViewPMF_def (pke : PKEScheme) (S : ∀ m, RSEncoding (F m) nRS k)
    (shareIdx : V → Fin u → Fin nRS) (J : Finset (Fin nRS))
    (toMsg : ∀ m, F m → (Fin (pke.msgLen m) → Bool)) (s : ∀ m, F m) (m : ℕ) :
    pkcRSSKAViewPMF pke S shareIdx J toMsg s m =
      (PMF.uniformFintype (Fin (k - 1) → F m)).bind fun a ↦
        (PMF.pi (fun _ : V ↦ pke.pubKeyPMF m)).bind fun pk ↦
          (PMF.pi (fun p : V × Fin u ↦ pke.encPMF m (pk p.1)
            (toMsg m ((S m).encode (s m) a (shareIdx p.1 p.2))))).map fun ct ↦ pkcViewPack pk
              (fun i r ↦ ct (i, r)) (fun j ↦ toMsg m ((S m).encode (s m) a j.1)) := by rfl

/-- `pkcRSSKAViewPMF` at security parameter `m` depends only on `s m`. -/
theorem pkcRSSKAViewPMF_congr (pke : PKEScheme) (S : ∀ m, RSEncoding (F m) nRS k)
    (shareIdx : V → Fin u → Fin nRS) (J : Finset (Fin nRS))
    (toMsg : ∀ m, F m → (Fin (pke.msgLen m) → Bool)) {s₀ s₁ : ∀ m, F m} {m : ℕ}
    (hs : s₀ m = s₁ m) :
    pkcRSSKAViewPMF pke S shareIdx J toMsg s₀ m =
      pkcRSSKAViewPMF pke S shareIdx J toMsg s₁ m := by simp only [pkcRSSKAViewPMF_def, hs]

/-- Intermediate hybrid view replacing the first `t` ciphertexts (ordered by
`Fintype.equivFin (V × Fin u)`) with encryptions of `fun _ ↦ false`. -/
def pkcHybridViewPMF (pke : PKEScheme) (S : ∀ m, RSEncoding (F m) nRS k)
    (shareIdx : V → Fin u → Fin nRS) (J : Finset (Fin nRS))
    (toMsg : ∀ m, F m → (Fin (pke.msgLen m) → Bool))
    (s : ∀ m, F m) (t m : ℕ) : PMF (PKCViewBit V nRS u pke J m → Bool) :=
  (PMF.uniformFintype (Fin (k - 1) → F m)).bind fun a ↦
    (PMF.pi (fun _ : V ↦ pke.pubKeyPMF m)).bind fun pk ↦
      (PMF.pi (fun p : V × Fin u ↦ pke.encPMF m (pk p.1)
        (if (Fintype.equivFin (V × Fin u) p).val < t then fun _ ↦ false
         else toMsg m ((S m).encode (s m) a (shareIdx p.1 p.2))))).map fun ct ↦
        pkcViewPack pk (fun i r ↦ ct (i, r)) (fun j ↦ toMsg m ((S m).encode (s m) a j.1))

/-- Definitional unfolding of `pkcHybridViewPMF`. -/
theorem pkcHybridViewPMF_def (pke : PKEScheme) (S : ∀ m, RSEncoding (F m) nRS k)
    (shareIdx : V → Fin u → Fin nRS) (J : Finset (Fin nRS))
    (toMsg : ∀ m, F m → (Fin (pke.msgLen m) → Bool)) (s : ∀ m, F m) (t m : ℕ) :
    pkcHybridViewPMF pke S shareIdx J toMsg s t m =
      (PMF.uniformFintype (Fin (k - 1) → F m)).bind fun a ↦
        (PMF.pi (fun _ : V ↦ pke.pubKeyPMF m)).bind fun pk ↦
          (PMF.pi (fun p : V × Fin u ↦ pke.encPMF m (pk p.1)
            (if (Fintype.equivFin (V × Fin u) p).val < t then fun _ ↦ false
             else toMsg m ((S m).encode (s m) a (shareIdx p.1 p.2))))).map fun ct ↦ pkcViewPack pk
               (fun i r ↦ ct (i, r)) (fun j ↦ toMsg m ((S m).encode (s m) a j.1)) := by rfl

/-- At hybrid index `t = 0`, `pkcHybridViewPMF` coincides with `pkcRSSKAViewPMF`. -/
@[simp] theorem pkcHybridViewPMF_zero (pke : PKEScheme) (S : ∀ m, RSEncoding (F m) nRS k)
    (shareIdx : V → Fin u → Fin nRS) (J : Finset (Fin nRS))
    (toMsg : ∀ m, F m → (Fin (pke.msgLen m) → Bool)) (s : ∀ m, F m) (m : ℕ) :
    pkcHybridViewPMF pke S shareIdx J toMsg s 0 m =
      pkcRSSKAViewPMF pke S shareIdx J toMsg s m := by
  simp [pkcHybridViewPMF_def, pkcRSSKAViewPMF_def]

private lemma pmf_bind_map_comm' {α β γ : Type*} (p : PMF α) (q : PMF β) (f : α → β → γ) :
    (p.bind fun a ↦ q.map (f a)) = q.bind fun b ↦ p.map fun a ↦ f a b :=
  PMF.bind_comm p q fun a b ↦ PMF.pure (f a b)

/-- At `t = |V| * u`, all ciphertexts encrypt `fun _ ↦ false`, and when `1 ≤ u ≤ k` and
`J.card = k - u`, `(k - 1)`-share RS uniformity makes the view independent of `s`. -/
theorem pkcHybridViewPMF_full_eq (pke : PKEScheme) (S : ∀ m, RSEncoding (F m) nRS k)
    (shareIdx : V → Fin u → Fin nRS) (J : Finset (Fin nRS))
    (toMsg : ∀ m, F m → (Fin (pke.msgLen m) → Bool))
    (hu1 : 1 ≤ u) (huk : u ≤ k) (hJ : J.card = k - u) (s₀ s₁ : ∀ m, F m) (m : ℕ) :
    pkcHybridViewPMF pke S shareIdx J toMsg s₀ (Fintype.card V * u) m =
      pkcHybridViewPMF pke S shareIdx J toMsg s₁ (Fintype.card V * u) m := by
  have hlt (p : V × Fin u) : (Fintype.equivFin (V × Fin u) p).val < Fintype.card V * u := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using (Fintype.equivFin (V × Fin u) p).isLt
  have hJle : J.card ≤ k - 1 := by omega
  have hform (s : ∀ m, F m) : pkcHybridViewPMF pke S shareIdx J toMsg s (Fintype.card V * u) m =
      (PMF.pi (fun _ : V ↦ pke.pubKeyPMF m)).bind fun pk ↦
        (PMF.pi (fun p : V × Fin u ↦ pke.encPMF m (pk p.1) (fun _ ↦ false))).bind fun ct ↦
          (PMF.uniformFintype (↥J → F m)).map fun y ↦
            pkcViewPack pk (fun i r ↦ ct (i, r)) (fun j ↦ toMsg m (y j)) := by
    rw [pkcHybridViewPMF_def]; simp_rw [hlt, ite_true]; rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun pk ↦ ?_); rw [pmf_bind_map_comm']
    refine congrArg (PMF.bind _) (funext fun ct ↦ ?_)
    rw [← (S m).encodeRestrict_map_uniform hJle (s m), PMF.map_comp]; rfl
  rw [hform s₀, hform s₁]

end Hybrids

/-! ### 3. `PMF` Product-Splitting Helpers and One-Step Hybrid Reduction -/

section OneStepHybrid

private lemma pmf_pi_map {ι : Type*} [Fintype ι] {α β : ι → Type*} [∀ i, Finite (α i)]
    (P : ∀ i, PMF (α i)) (f : ∀ i, α i → β i) :
    PMF.pi (fun i ↦ (P i).map (f i)) = (PMF.pi P).map (fun x i ↦ f i (x i)) := by
  classical
  have : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  ext y; rw [PMF.pi_apply, PMF.map_apply, tsum_fintype]
  simp_rw [PMF.map_apply, tsum_fintype, PMF.pi_apply]
  rw [Fintype.prod_sum fun i a ↦ if y i = f i a then P i a else 0]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : y = fun i ↦ f i (x i)
  · simp [hx]
  · simp only [hx, ite_false]; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hi₀)

private lemma pmf_pi_eq_bind_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Finite (α i)] (P : ∀ i, PMF (α i)) (i₀ : ι) :
    PMF.pi P = (P i₀).bind fun x₀ ↦ (PMF.pi P).map fun x ↦ Function.update x i₀ x₀ := by
  classical
  have : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  ext y; rw [PMF.pi_apply, PMF.bind_apply, tsum_eq_single (y i₀)]
  · rw [PMF.map_apply, tsum_fintype]; symm
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ P i (y i)) (Finset.mem_univ i₀)]; congr 1
    trans ∑ b : ∀ i, α i, if ∀ i ≠ i₀, b i = y i then PMF.pi P b else 0
    · refine Finset.sum_congr rfl fun b _ ↦ ?_; split_ifs with h1 h2 h3 <;> try rfl
      · exact absurd (fun i hi ↦ by simpa [Function.update_of_ne hi] using (congrFun h1 i).symm) h2
      · exact absurd (funext fun i ↦ if hi : i = i₀ then by rw [hi, Function.update_self]
          else by simp [hi, h3 i hi]) h1
    rw [← Finset.sum_filter]; trans ∑ a : α i₀, PMF.pi P (Function.update y i₀ a)
    · exact Finset.sum_bij (fun (x : ∀ i, α i) _ ↦ x i₀) (fun _ _ ↦ Finset.mem_univ _)
        (fun x₁ hx₁ x₂ hx₂ h12 ↦ funext fun i ↦ if hi : i = i₀ then hi.symm ▸ h12
          else ((Finset.mem_filter.mp hx₁).2 i hi).trans
            ((Finset.mem_filter.mp hx₂).2 i hi).symm)
        (fun a _ ↦ ⟨Function.update y i₀ a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i hi ↦ Function.update_of_ne hi _ _⟩, Function.update_self i₀ a y⟩)
        (fun x hx ↦ congrArg (PMF.pi P) <| funext fun i ↦ if hi : i = i₀ then
          by subst hi; simp else by simp [hi, (Finset.mem_filter.mp hx).2 i hi])
    have hterm (a : α i₀) : PMF.pi P (Function.update y i₀ a) =
        P i₀ a * ∏ i ∈ Finset.univ.erase i₀, P i (y i) := by
      rw [PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ
        (fun i ↦ P i (Function.update y i₀ a i)) (Finset.mem_univ i₀), Function.update_self]
      exact congrArg (P i₀ a * ·) (Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1])
    simp_rw [hterm, ← Finset.sum_mul]
    rw [show ∑ a : α i₀, P i₀ a = 1 from by simpa only [tsum_fintype] using (P i₀).tsum_coe,
      one_mul]
  · intro x₀ hx₀; rw [PMF.map_apply]
    refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun x ↦ ?_)
    split_ifs with h <;> [exact absurd (by simpa using (congrFun h i₀).symm) hx₀; rfl]

private lemma pmf_sum_toReal_eq_one' {α : Type*} [Fintype α] (R : PMF α) :
    ∑ a : α, (R a).toReal = 1 := by
  have htsum : ∑ a : α, R a = 1 := by simpa only [tsum_fintype] using R.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ ↦ R.apply_ne_top a), htsum, ENNReal.toReal_one]

private lemma toReal_bind_map_eq_sum {α β : Type*} [Fintype α]
    (R : PMF α) (f : α → PMF (β → Bool)) (d : (β → Bool) → Bool) :
    (((R.bind f).map d) true).toReal = ∑ ω : α, (R ω).toReal * (((f ω).map d) true).toReal := by
  rw [PMF.map_bind, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
  · exact fun ω _ ↦ ENNReal.mul_ne_top (R.apply_ne_top ω) (((f ω).map d).apply_ne_top true)

private def msgAt {pke : PKEScheme} (m : ℕ) (v : Fin (pke.msgLen m) → Bool) (n : ℕ) :
    Fin (pke.msgLen n) → Bool :=
  if h : n = m then fun i ↦ v (i.cast (congrArg pke.msgLen h)) else fun _ ↦ false

private lemma msgAt_self {pke : PKEScheme} (m : ℕ) (v : Fin (pke.msgLen m) → Bool) :
    msgAt m v m = v := by simp [msgAt]

private lemma pubEncPMF_congr {pke : PKEScheme} {m₀ m₁ : ∀ n, Fin (pke.msgLen n) → Bool}
    {n : ℕ} (h : m₀ n = m₁ n) : pke.pubEncPMF m₀ n = pke.pubEncPMF m₁ n := by
  simp only [PKEScheme.pubEncPMF_def, h]

private def stepOtherMsg {V : Type*} [Fintype V] {F : ℕ → Type*} [∀ m, Field (F m)]
    {pke : PKEScheme} {nRS k u : ℕ} (S : ∀ m, RSEncoding (F m) nRS k)
    (shareIdx : V → Fin u → Fin nRS) (toMsg : ∀ m, F m → (Fin (pke.msgLen m) → Bool))
    (s : ∀ m, F m) (t m : ℕ) (a : Fin (k - 1) → F m) (p : V × Fin u) :
    Fin (pke.msgLen m) → Bool :=
  if (Fintype.equivFin (V × Fin u) p).val < t then fun _ ↦ false
  else toMsg m ((S m).encode (s m) a (shareIdx p.1 p.2))

private def auxCoinsPMF {V : Type*} [Fintype V] {F : ℕ → Type*}
    [∀ m, Field (F m)] [∀ m, Fintype (F m)] (pke : PKEScheme) (k u m : ℕ) :
    PMF ((Fin (k - 1) → F m) × (V → Fin (pke.pkLen m) → Bool) ×
      ((V × Fin u) → Fin (pke.encCoinLen m) → Bool)) :=
  (PMF.uniformFintype (Fin (k - 1) → F m)).bind fun a ↦
    (PMF.pi (fun _ : V ↦ pke.pubKeyPMF m)).bind fun pkOther ↦
      (PMF.pi (fun _ : V × Fin u ↦ PMF.uniformFintype (Fin (pke.encCoinLen m) → Bool))).map
        fun encCoins ↦ (a, pkOther, encCoins)

private def stepRed {V : Type*} [Fintype V] [DecidableEq V] {F : ℕ → Type*} [∀ m, Field (F m)]
    {pke : PKEScheme} {nRS k u : ℕ} (S : ∀ m, RSEncoding (F m) nRS k)
    (shareIdx : V → Fin u → Fin nRS) (J : Finset (Fin nRS))
    (toMsg : ∀ m, F m → (Fin (pke.msgLen m) → Bool)) (s : ∀ m, F m) (t m : ℕ) (p₀ : V × Fin u)
    (ω : (Fin (k - 1) → F m) × (V → Fin (pke.pkLen m) → Bool) ×
      ((V × Fin u) → Fin (pke.encCoinLen m) → Bool))
    (v : Fin (pke.pkLen m) ⊕ Fin (pke.ctLen m) → Bool) :
    PKCViewBit V nRS u pke J m → Bool :=
  let pkOf (i : V) := if i = p₀.1 then v ∘ Sum.inl else ω.2.1 i
  let ctOf (p : V × Fin u) :=
    if p = p₀ then v ∘ Sum.inr
    else pke.encFun m (pkOf p.1) (stepOtherMsg S shareIdx toMsg s t m ω.1 p) (ω.2.2 p)
  pkcViewPack pkOf (fun i r ↦ ctOf (i, r)) (fun j ↦ toMsg m ((S m).encode (s m) ω.1 j.1))

private lemma pkcHybridStep_decomp {V : Type*} [Fintype V] [DecidableEq V] {F : ℕ → Type*}
    [∀ m, Field (F m)] [∀ m, Fintype (F m)] {nRS k u : ℕ}
    (pke : PKEScheme) (S : ∀ m, RSEncoding (F m) nRS k)
    (shareIdx : V → Fin u → Fin nRS) (J : Finset (Fin nRS))
    (toMsg : ∀ m, F m → (Fin (pke.msgLen m) → Bool))
    (s : ∀ m, F m) (t m : ℕ) (ht : t < Fintype.card V * u)
    (targetMsg : (Fin (k - 1) → F m) → Fin (pke.msgLen m) → Bool) :
    let p₀ : V × Fin u :=
      (Fintype.equivFin (V × Fin u)).symm ⟨t, by rw [Fintype.card_prod, Fintype.card_fin]; exact ht⟩
    ((PMF.uniformFintype (Fin (k - 1) → F m)).bind fun a ↦
      (PMF.pi (fun _ : V ↦ pke.pubKeyPMF m)).bind fun pk ↦
        (PMF.pi (fun p : V × Fin u ↦ pke.encPMF m (pk p.1)
          (if p = p₀ then targetMsg a else stepOtherMsg S shareIdx toMsg s t m a p))).map
          fun ct ↦ pkcViewPack pk (fun i r ↦ ct (i, r))
            (fun j ↦ toMsg m ((S m).encode (s m) a j.1))) =
      (auxCoinsPMF pke k u m).bind fun ω ↦
        (pke.pubEncPMF (msgAt m (targetMsg ω.1)) m).map
          (stepRed S shareIdx J toMsg s t m p₀ ω) := by
  intro p₀; dsimp only [auxCoinsPMF]; rw [PMF.bind_bind]
  refine congrArg (PMF.bind (PMF.uniformFintype (Fin (k - 1) → F m))) (funext fun a ↦ ?_)
  rw [PMF.bind_bind]
  conv_lhs =>
    rw [pmf_pi_eq_bind_update (fun _ : V ↦ pke.pubKeyPMF m) p₀.1, PMF.bind_bind]
    simp only [PMF.bind_map]; rw [PMF.bind_comm]
  refine congrArg (PMF.bind (PMF.pi (fun _ : V ↦ pke.pubKeyPMF m))) (funext fun pkOther ↦ ?_)
  rw [PMF.bind_map]; dsimp only [Function.comp_def]
  let msgOf (p : V × Fin u) :=
    if p = p₀ then targetMsg a else stepOtherMsg S shareIdx toMsg s t m a p
  let U := PMF.uniformFintype (Fin (pke.encCoinLen m) → Bool)
  let PU := PMF.pi (fun _ : V × Fin u ↦ U)
  have hct_split (pkStar : Fin (pke.pkLen m) → Bool) :
      (PMF.pi fun p : V × Fin u ↦ pke.encPMF m (Function.update pkOther p₀.1 pkStar p.1)
        (msgOf p)) = U.bind fun c₀ ↦ PU.map fun encCoins p ↦
          pke.encFun m (Function.update pkOther p₀.1 pkStar p.1) (msgOf p)
            (Function.update encCoins p₀ c₀ p) := by
    simp_rw [PKEScheme.encPMF_def, pmf_pi_map]
    conv_lhs => rw [pmf_pi_eq_bind_update (fun _ : V × Fin u ↦ U) p₀, PMF.map_bind]
    refine congrArg (PMF.bind U) (funext fun c₀ ↦ ?_); rw [PMF.map_comp]; rfl
  have hswap (pkStar : Fin (pke.pkLen m) → Bool) :
      (U.bind fun c₀ ↦ PU.map fun encCoins ↦ pkcViewPack (Function.update pkOther p₀.1 pkStar)
        (fun i r ↦ pke.encFun m (Function.update pkOther p₀.1 pkStar i) (msgOf (i, r))
          (Function.update encCoins p₀ c₀ (i, r))) (fun j ↦ toMsg m ((S m).encode (s m) a j.1))) =
      PU.bind fun encCoins ↦ (pke.encPMF m pkStar (targetMsg a)).map fun ctStar ↦
        stepRed S shareIdx J toMsg s t m p₀ (a, pkOther, encCoins) (Sum.elim pkStar ctStar) := by
    rw [pmf_bind_map_comm']; refine congrArg (PMF.bind _) (funext fun encCoins ↦ ?_)
    rw [PKEScheme.encPMF_def, PMF.map_comp]; refine congrArg (PMF.map · _) (funext fun c₀ ↦ ?_)
    dsimp only [Function.comp_def, stepRed, msgOf]; congr 1
    · ext i b; by_cases hi : i = p₀.1 <;> simp [hi]
    · ext i r b; by_cases hp : (i, r) = p₀
      · simp [← hp]
      · have hpk : Function.update pkOther p₀.1 pkStar i = (if i = p₀.1 then
            (Sum.elim pkStar (pke.encFun m pkStar (targetMsg a) c₀)) ∘ Sum.inl else pkOther i) := by
          by_cases hi : i = p₀.1 <;> simp [hi]
        simp [hp, hpk]
  conv_lhs => arg 2; ext pkStar; rw [hct_split pkStar, PMF.map_bind]
  conv_lhs => arg 2; ext pkStar; simp only [PMF.map_comp, Function.comp_def]; rw [hswap pkStar]
  conv_lhs => rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun encCoins ↦ ?_)
  conv_rhs => rw [PKEScheme.pubEncPMF_def, PMF.map_bind]
  refine congrArg (PMF.bind (pke.pubKeyPMF m)) (funext fun pkStar ↦ ?_)
  rw [msgAt_self, PMF.map_comp]; rfl

private lemma stepRed_hasMultiCircuitSize {V : Type*} [Fintype V] [DecidableEq V]
    {F : ℕ → Type*} [∀ m, Field (F m)] {pke : PKEScheme} {nRS k u : ℕ}
    (S : ∀ m, RSEncoding (F m) nRS k) (shareIdx : V → Fin u → Fin nRS)
    (J : Finset (Fin nRS)) (toMsg : ∀ m, F m → (Fin (pke.msgLen m) → Bool))
    (s : ∀ m, F m) (t m : ℕ) (p₀ : V × Fin u)
    (ω : (Fin (k - 1) → F m) × (V → Fin (pke.pkLen m) → Bool) ×
      ((V × Fin u) → Fin (pke.encCoinLen m) → Bool)) :
    HasMultiCircuitSize (stepRed S shareIdx J toMsg s t m p₀ ω)
      ((Fintype.card V * u) * pke.encSizePoly.eval m) := by
  let ctOf (p : V × Fin u) (v : Fin (pke.pkLen m) ⊕ Fin (pke.ctLen m) → Bool) :=
    if p = p₀ then v ∘ Sum.inr else pke.encFun m (if p.1 = p₀.1 then v ∘ Sum.inl else ω.2.1 p.1)
      (stepOtherMsg S shareIdx toMsg s t m ω.1 p) (ω.2.2 p)
  have hct_size (p : V × Fin u) :
      HasMultiCircuitSize (fun v ↦ ctOf p v) (pke.encSizePoly.eval m) := by
    by_cases hp : p = p₀
    · exact ((HasMultiCircuitSize.relabel Sum.inr).congr fun _ ↦
        funext fun _ ↦ by simp [ctOf, hp]).mono (Nat.zero_le _)
    · by_cases hi : p.1 = p₀.1
      · have henc := (HasMultiCircuitSize.relabel
          (α := Fin (pke.pkLen m) ⊕ Fin (pke.ctLen m)) Sum.inl).comp
          (pke.encFun_hasMultiCircuitSize_pk m
            (stepOtherMsg S shareIdx toMsg s t m ω.1 p) (ω.2.2 p))
        rw [Nat.zero_add] at henc
        exact henc.congr fun _ ↦ funext fun _ ↦ by
          simp only [ctOf, hp, hi, ite_false, ite_true]; rfl
      · exact ((HasMultiCircuitSize.const_bool (pke.encFun m (ω.2.1 p.1)
          (stepOtherMsg S shareIdx toMsg s t m ω.1 p) (ω.2.2 p))).congr fun _ ↦
            funext fun _ ↦ by simp [ctOf, hp, hi]).mono (Nat.zero_le _)
  have hpi := HasMultiCircuitSize.id.pair (HasMultiCircuitSize.pi_fun hct_size)
  rw [Nat.zero_add, Fintype.card_prod, Fintype.card_fin] at hpi
  let g : PKCViewBit V nRS u pke J m →
      Bool ⊕ ((Fin (pke.pkLen m) ⊕ Fin (pke.ctLen m)) ⊕ ((V × Fin u) × Fin (pke.ctLen m))) :=
    fun x ↦ match pkcViewBitEquiv V nRS u pke J m x with
      | .inl (i, b) => if i = p₀.1 then .inr (.inl (.inl b)) else .inl (ω.2.1 i b)
      | .inr (.inl ((i, r), b)) => .inr (.inr ((i, r), b))
      | .inr (.inr (j, b)) => .inl (toMsg m ((S m).encode (s m) ω.1 j.1) b)
  refine (hpi.comp (HasMultiCircuitSize.of_wire_bool g)).mono (by simp) |>.congr fun _ ↦
    funext fun x ↦ ?_
  dsimp only [stepRed, pkcViewPack, g]
  cases pkcViewBitEquiv V nRS u pke J m x with
  | inl p => by_cases hi : p.1 = p₀.1 <;> simp [hi]
  | inr q => rcases q with ⟨⟨i, r⟩, b⟩ | ⟨j, b⟩ <;> simp [ctOf]

/-- One-step hybrid indistinguishability: replacing the `t`-th encrypted share (`t < |V| * u`)
with an encryption of `fun _ ↦ false` preserves computational indistinguishability. -/
theorem pkcHybridViewPMF_step {V : Type*} [Fintype V] {F : ℕ → Type*}
    [∀ m, Field (F m)] [∀ m, Fintype (F m)] {nRS k u : ℕ}
    (pke : PKEScheme) (S : ∀ m, RSEncoding (F m) nRS k)
    (shareIdx : V → Fin u → Fin nRS) (J : Finset (Fin nRS))
    (toMsg : ∀ m, F m → (Fin (pke.msgLen m) → Bool))
    (hsec : pke.IsINDCPA) (s : ∀ m, F m) {t : ℕ} (ht : t < Fintype.card V * u) :
    ComputationallyIndistinguishable
      (pkcHybridViewPMF pke S shareIdx J toMsg s t)
      (pkcHybridViewPMF pke S shareIdx J toMsg s (t + 1)) := by
  classical
  rw [computationallyIndistinguishable_iff]; intro pD D hD
  let eVU := Fintype.equivFin (V × Fin u)
  let p₀ : V × Fin u := eVU.symm ⟨t, by rw [Fintype.card_prod, Fintype.card_fin]; exact ht⟩
  let advAt (m : ℕ) (ω : (Fin (k - 1) → F m) × (V → Fin (pke.pkLen m) → Bool) ×
      ((V × Fin u) → Fin (pke.encCoinLen m) → Bool)) : ℝ :=
    distinguishingAdvantage
      (pke.pubEncPMF (msgAt m (toMsg m ((S m).encode (s m) ω.1 (shareIdx p₀.1 p₀.2)))) m)
      (pke.pubEncPMF (fun _ _ ↦ false) m) (D m ∘ stepRed S shareIdx J toMsg s t m p₀ ω)
  have hex (m : ℕ) : ∃ ω₀,
      distinguishingAdvantage (pkcHybridViewPMF pke S shareIdx J toMsg s t m)
        (pkcHybridViewPMF pke S shareIdx J toMsg s (t + 1) m) (D m) ≤ advAt m ω₀ := by
    obtain ⟨ω₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (advAt m)
      ⟨⟨fun _ ↦ 0, fun _ _ ↦ false, fun _ _ ↦ false⟩, Finset.mem_univ _⟩
    refine ⟨ω₀, ?_⟩
    have hv : (Fintype.equivFin (V × Fin u) p₀).val = t := congrArg Fin.val (eVU.apply_symm_apply _)
    have hdecomp_t : pkcHybridViewPMF pke S shareIdx J toMsg s t m =
        (auxCoinsPMF pke k u m).bind fun ω ↦
          (pke.pubEncPMF (msgAt m (toMsg m ((S m).encode (s m) ω.1 (shareIdx p₀.1 p₀.2)))) m).map
            (stepRed S shareIdx J toMsg s t m p₀ ω) := by
      rw [pkcHybridViewPMF_def]
      simp_rw [show ∀ (a : Fin (k - 1) → F m) (pk : V → Fin (pke.pkLen m) → Bool),
          (PMF.pi fun p : V × Fin u ↦ pke.encPMF m (pk p.1)
            (if (Fintype.equivFin (V × Fin u) p).val < t then fun _ ↦ false
             else toMsg m ((S m).encode (s m) a (shareIdx p.1 p.2)))) =
          PMF.pi fun p : V × Fin u ↦ pke.encPMF m (pk p.1) (if p = p₀ then
            toMsg m ((S m).encode (s m) a (shareIdx p₀.1 p₀.2))
            else stepOtherMsg S shareIdx toMsg s t m a p) from fun a pk ↦
        congrArg PMF.pi <| funext fun p ↦ congrArg (pke.encPMF m (pk p.1)) <| by
          by_cases hp : p = p₀ <;> simp [stepOtherMsg, hp, hv]]
      exact pkcHybridStep_decomp pke S shareIdx J toMsg s t m ht
        (fun a ↦ toMsg m ((S m).encode (s m) a (shareIdx p₀.1 p₀.2)))
    have hdecomp_succ : pkcHybridViewPMF pke S shareIdx J toMsg s (t + 1) m =
        (auxCoinsPMF pke k u m).bind fun ω ↦
          (pke.pubEncPMF (fun _ _ ↦ false) m).map (stepRed S shareIdx J toMsg s t m p₀ ω) := by
      rw [pkcHybridViewPMF_def]
      simp_rw [show ∀ (a : Fin (k - 1) → F m) (pk : V → Fin (pke.pkLen m) → Bool),
          (PMF.pi fun p : V × Fin u ↦ pke.encPMF m (pk p.1)
            (if (Fintype.equivFin (V × Fin u) p).val < t + 1 then fun _ ↦ false
             else toMsg m ((S m).encode (s m) a (shareIdx p.1 p.2)))) =
          PMF.pi fun p : V × Fin u ↦ pke.encPMF m (pk p.1) (if p = p₀ then fun _ ↦ false
            else stepOtherMsg S shareIdx toMsg s t m a p) from fun a pk ↦
        congrArg PMF.pi <| funext fun p ↦ congrArg (pke.encPMF m (pk p.1)) <| by
          by_cases hp : p = p₀
          · subst hp; simp [hv]
          · have hne : (Fintype.equivFin (V × Fin u) p).val ≠ t := fun h ↦
              hp (eVU.injective ((Fin.ext h).trans (eVU.apply_symm_apply _).symm))
            have hlt : ((Fintype.equivFin (V × Fin u) p).val < t + 1) ↔
                ((Fintype.equivFin (V × Fin u) p).val < t) := by omega
            simp [stepOtherMsg, hp, hlt]]
      refine (pkcHybridStep_decomp pke S shareIdx J toMsg s t m ht (fun _ _ ↦ false)).trans ?_
      exact congrArg (PMF.bind _) <| funext fun ω ↦
        by rw [pubEncPMF_congr (m₁ := fun _ _ ↦ false) (by simp [msgAt])]
    rw [distinguishingAdvantage_def, hdecomp_t, hdecomp_succ,
      toReal_bind_map_eq_sum, toReal_bind_map_eq_sum, ← Finset.sum_sub_distrib]
    simp_rw [PMF.map_comp, ← mul_sub]
    calc |∑ ω, (auxCoinsPMF pke k u m ω).toReal * _|
        ≤ ∑ ω, |(auxCoinsPMF pke k u m ω).toReal * _| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ω, (auxCoinsPMF pke k u m ω).toReal * advAt m ω := Finset.sum_congr rfl fun ω _ ↦ by
          dsimp only [advAt]; rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
            distinguishingAdvantage_def]
      _ ≤ ∑ ω, (auxCoinsPMF pke k u m ω).toReal * advAt m ω₀ := Finset.sum_le_sum fun ω _ ↦
          mul_le_mul_of_nonneg_left (hmax ω (Finset.mem_univ ω)) ENNReal.toReal_nonneg
      _ = advAt m ω₀ := by rw [← Finset.sum_mul, pmf_sum_toReal_eq_one', one_mul]
  let ω_opt := fun m ↦ (hex m).choose
  let m₀ (m : ℕ) := toMsg m ((S m).encode (s m) (ω_opt m).1 (shareIdx p₀.1 p₀.2))
  let D' (m : ℕ) (v : _) := D m (stepRed S shareIdx J toMsg s t m p₀ (ω_opt m) v)
  have hD' (m : ℕ) : HasCircuitSize (D' m)
      ((Polynomial.C (Fintype.card V * u) * pke.encSizePoly + pD).eval m) := by
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using
      hasCircuitSize_comp (stepRed_hasMultiCircuitSize S shareIdx J toMsg s t m p₀ (ω_opt m)) (hD m)
  have hind := hsec.computationallyIndistinguishable m₀ (fun _ _ ↦ false)
  rw [computationallyIndistinguishable_iff] at hind
  refine (hind (Polynomial.C (Fintype.card V * u) * pke.encSizePoly + pD) D' hD').mono
    ⟨0, fun m _ ↦ ?_⟩
  rw [abs_of_nonneg (distinguishingAdvantage_nonneg _ _ _),
    abs_of_nonneg (distinguishingAdvantage_nonneg _ _ _)]
  have hle := (hex m).choose_spec; dsimp only [advAt] at hle
  rwa [← pubEncPMF_congr (msgAt_self m (m₀ m))]

end OneStepHybrid

/-! ### 4. Lemma 1: Computational Indistinguishability and Secret-Recovery Bound -/

section Lemma1

variable {V : Type*} [Fintype V] {F : ℕ → Type*} [∀ m, Field (F m)] [∀ m, Fintype (F m)]
  {pke : PKEScheme} {nRS k u : ℕ}

private lemma pkcRSSKA_indist_hybrid (S : ∀ m, RSEncoding (F m) nRS k)
    (shareIdx : V → Fin u → Fin nRS) (J : Finset (Fin nRS))
    (toMsg : ∀ m, F m → (Fin (pke.msgLen m) → Bool)) (hsec : pke.IsINDCPA) (s : ∀ m, F m) :
    ∀ t : ℕ, t ≤ Fintype.card V * u →
      ComputationallyIndistinguishable
        (pkcRSSKAViewPMF pke S shareIdx J toMsg s)
        (pkcHybridViewPMF pke S shareIdx J toMsg s t)
  | 0, _ => by
    rw [show pkcHybridViewPMF pke S shareIdx J toMsg s 0 = _ from
      funext (pkcHybridViewPMF_zero pke S shareIdx J toMsg s)]
    exact ComputationallyIndistinguishable.refl _
  | t + 1, ht =>
    (pkcRSSKA_indist_hybrid S shareIdx J toMsg hsec s t (Nat.le_of_succ_le ht)).trans
      (pkcHybridViewPMF_step pke S shareIdx J toMsg hsec s ht)

/-- **Lemma 1 (View Indistinguishability)** (`main.tex:272–279`): if `pke` is IND-CPA secure,
each terminal receives `u` encrypted shares (`1 ≤ u ≤ k`), and `k - u` shares are publicly
revealed (`J.card = k - u`), then the PKC public view distributions for any two secrets `s₀, s₁`
are computationally indistinguishable against non-uniform PPT adversaries. -/
theorem lemma1_pkcRSSKA_computationallyIndistinguishable
    (S : ∀ m, RSEncoding (F m) nRS k) (shareIdx : V → Fin u → Fin nRS)
    (J : Finset (Fin nRS)) (toMsg : ∀ m, F m → (Fin (pke.msgLen m) → Bool))
    (hsec : pke.IsINDCPA) (hu1 : 1 ≤ u) (huk : u ≤ k) (hJ : J.card = k - u) (s₀ s₁ : ∀ m, F m) :
    ComputationallyIndistinguishable
      (pkcRSSKAViewPMF pke S shareIdx J toMsg s₀)
      (pkcRSSKAViewPMF pke S shareIdx J toMsg s₁) := by
  have h0 := pkcRSSKA_indist_hybrid S shareIdx J toMsg hsec s₀ (Fintype.card V * u) le_rfl
  have h1 := (pkcRSSKA_indist_hybrid S shareIdx J toMsg hsec s₁ (Fintype.card V * u) le_rfl).symm
  have hfull : pkcHybridViewPMF pke S shareIdx J toMsg s₀ (Fintype.card V * u) =
      pkcHybridViewPMF pke S shareIdx J toMsg s₁ (Fintype.card V * u) :=
    funext fun m ↦ pkcHybridViewPMF_full_eq pke S shareIdx J toMsg hu1 huk hJ s₀ s₁ m
  exact h0.trans (hfull ▸ h1)

private lemma hasCircuitSize_eq_const {α : Type*} [Fintype α] (c : α → Bool) :
    HasCircuitSize (fun w : α → Bool ↦ decide (w = c)) (2 * Fintype.card α + 1) := by
  have hcoord (j : α) : HasCircuitSize (fun w : α → Bool ↦ decide (w j ≠ c j)) 1 := by
    cases c j <;> [exact ⟨Circuit.var j, by simp, fun _ ↦ by simp⟩;
      exact ⟨(Circuit.var j).compl, by simp, fun _ ↦ by simp⟩]
  obtain ⟨C, hC, hev⟩ := hasCircuitSize_finset_any (Finset.univ : Finset α) fun j _ ↦ hcoord j
  refine ⟨C.compl, by simpa [Nat.mul_comm, Circuit.size_compl] using Nat.add_le_add_right hC 1,
    fun w ↦ ?_⟩
  rw [Circuit.eval_compl, hev w, Bool.compl_eq_bnot]
  by_cases hw : w = c
  · simp [hw]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hw; simpa [hw] using ⟨j, hj⟩

/-- **Lemma 1 (PPT Secret-Recovery Bound)** (`main.tex:272–279`): under the hypotheses of Lemma 1,
if `toMsg m` is injective and `pke.msgLen m` is polynomially bounded, any polynomial-size
adversary `A` predicting `toMsg m s` from the PKC public view when `s ~ uniform (F m)` succeeds
with probability at most `|F m|⁻¹ + negl m` for a negligible function `negl`. -/
theorem lemma1_pkcRSSKA_secret_recovery_advantage
    (S : ∀ m, RSEncoding (F m) nRS k) (shareIdx : V → Fin u → Fin nRS)
    (J : Finset (Fin nRS)) (toMsg : ∀ m, F m → (Fin (pke.msgLen m) → Bool))
    (hsec : pke.IsINDCPA) (hu1 : 1 ≤ u) (huk : u ≤ k) (hJ : J.card = k - u)
    (hinj : ∀ m, Function.Injective (toMsg m))
    (hmsg : ∃ pMsg : Polynomial ℕ, ∀ m, pke.msgLen m ≤ pMsg.eval m) (pA : Polynomial ℕ)
    (A : ∀ m, (PKCViewBit V nRS u pke J m → Bool) → (Fin (pke.msgLen m) → Bool))
    (hA : ∀ m, HasMultiCircuitSize (A m) (pA.eval m)) :
    ∃ negl : ℕ → ℝ, IsNegligible negl ∧ ∀ m : ℕ,
      (((PMF.uniformFintype (F m)).bind fun s ↦
        (pkcRSSKAViewPMF pke S shareIdx J toMsg
          (fun n ↦ if h : n = m then cast (congrArg F h.symm) s else 0) m).map
            fun v ↦ decide (A m v = toMsg m s)) true).toReal ≤
        (Fintype.card (F m) : ℝ)⁻¹ + negl m := by
  classical
  rcases hmsg with ⟨pMsg, hpMsg⟩
  let view0 (m : ℕ) := pkcHybridViewPMF pke S shareIdx J toMsg (fun _ ↦ 0) (Fintype.card V * u) m
  let succP (m : ℕ) (s : F m) : ℝ := (((pkcRSSKAViewPMF pke S shareIdx J toMsg
    (fun n ↦ if h : n = m then cast (congrArg F h.symm) s else 0) m).map
      fun v ↦ decide (A m v = toMsg m s)) true).toReal
  let succQ (m : ℕ) (s : F m) : ℝ :=
    ((view0 m).map (fun v ↦ decide (A m v = toMsg m s)) true).toReal
  have hmax_s (m : ℕ) : ∃ s₀ : F m, ∀ s : F m,
      succP m s - succQ m s ≤ |succP m s₀ - succQ m s₀| := by
    obtain ⟨s₀, _, hs₀⟩ := Finset.exists_max_image (Finset.univ : Finset (F m))
      (fun s ↦ |succP m s - succQ m s|) ⟨0, Finset.mem_univ 0⟩
    exact ⟨s₀, fun s ↦ (le_abs_self _).trans (hs₀ s (Finset.mem_univ s))⟩
  let sStar (m : ℕ) : F m := (hmax_s m).choose
  let DStar (m : ℕ) (v : PKCViewBit V nRS u pke J m → Bool) : Bool :=
    decide (A m v = toMsg m (sStar m))
  have hDStar (m : ℕ) : HasCircuitSize (DStar m) ((pA + Polynomial.C 2 * pMsg + 1).eval m) := by
    refine (hasCircuitSize_comp (hA m) (hasCircuitSize_eq_const (toMsg m (sStar m)))).mono ?_
    simp only [Fintype.card_fin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_one]; have hm := hpMsg m; omega
  have hind := pkcRSSKA_indist_hybrid S shareIdx J toMsg hsec sStar (Fintype.card V * u) le_rfl
  rw [computationallyIndistinguishable_iff] at hind
  refine ⟨fun m ↦ distinguishingAdvantage (pkcRSSKAViewPMF pke S shareIdx J toMsg sStar m)
    (pkcHybridViewPMF pke S shareIdx J toMsg sStar (Fintype.card V * u) m) (DStar m),
    hind (pA + Polynomial.C 2 * pMsg + 1) DStar hDStar, fun m ↦ ?_⟩
  have hbind_eq : (((PMF.uniformFintype (F m)).bind fun s ↦ (pkcRSSKAViewPMF pke S shareIdx J toMsg
      (fun n ↦ if h : n = m then cast (congrArg F h.symm) s else 0) m).map fun v ↦
        decide (A m v = toMsg m s)) true).toReal = (Fintype.card (F m) : ℝ)⁻¹ * ∑ s, succP m s := by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · simp_rw [PMF.uniformFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ← Finset.mul_sum]; rfl
    · exact fun s _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ s) (PMF.apply_ne_top _ true)
  have hQ_sum : ∑ s : F m, succQ m s ≤ 1 := by
    have hterm (s : F m) :
        succQ m s = ∑ v, if A m v = toMsg m s then (view0 m v).toReal else 0 := by
      dsimp only [succQ]; rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
      · exact Finset.sum_congr rfl fun v _ ↦ by by_cases hv : A m v = toMsg m s <;> simp [hv]
      · exact fun v _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]
    simp_rw [hterm]; rw [Finset.sum_comm, ← pmf_sum_toReal_eq_one' (view0 m)]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    by_cases hex : ∃ s : F m, A m v = toMsg m s
    · rcases hex with ⟨s₀, hs₀⟩; rw [Finset.sum_eq_single s₀]
      · simp [hs₀]
      · exact fun s _ hne ↦ ite_eq_right fun h ↦ hne ((hinj m) (h.symm.trans hs₀))
      · simp
    · simp only [show ∀ s, A m v ≠ toMsg m s from fun s hs ↦ hex ⟨s, hs⟩, ite_false,
        Finset.sum_const_zero]; exact ENNReal.toReal_nonneg
  have hQ_avg : (Fintype.card (F m) : ℝ)⁻¹ * ∑ s : F m, succQ m s ≤ (Fintype.card (F m) : ℝ)⁻¹ :=
    (mul_le_mul_of_nonneg_left hQ_sum (by positivity)).trans_eq (mul_one _)
  have hgap_eq : |succP m (sStar m) - succQ m (sStar m)| =
      distinguishingAdvantage (pkcRSSKAViewPMF pke S shareIdx J toMsg sStar m)
        (pkcHybridViewPMF pke S shareIdx J toMsg sStar (Fintype.card V * u) m) (DStar m) := by
    dsimp only [succP, succQ, view0, DStar]
    rw [distinguishingAdvantage_def,
      pkcRSSKAViewPMF_congr pke S shareIdx J toMsg (m := m) (s₁ := sStar) (by simp),
      pkcHybridViewPMF_full_eq pke S shareIdx J toMsg hu1 huk hJ (fun _ ↦ 0) sStar m]
  have hdiff : (Fintype.card (F m) : ℝ)⁻¹ * ∑ s : F m, succP m s -
      (Fintype.card (F m) : ℝ)⁻¹ * ∑ s : F m, succQ m s ≤
      |succP m (sStar m) - succQ m (sStar m)| := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.mpr Fintype.card_pos).ne', one_mul])
    simpa [sStar, Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ (hmax_s m).choose_spec s
  rw [hbind_eq]; linarith

end Lemma1

/-! ### 5. Concrete Non-Vacuity and Separation Witnesses over `ZMod 5` -/

section ConcreteWitness

local instance instFactPrimeFivePKC : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private def zeroPKE3 : PKEScheme where
  pkLen _ := 1; skLen _ := 1; msgLen _ := 3; ctLen _ := 1; kgCoinLen _ := 0; encCoinLen _ := 0
  keyGen _ _ := fun _ ↦ false; enc _ _ := fun _ ↦ false; dec _ _ := fun _ ↦ false
  kgSizePoly := 0; encSizePoly := 0; decSizePoly := 0
  keyGen_hasSize _ := (HasMultiCircuitSize.const_bool _).mono (by simp)
  enc_hasSize _ := (HasMultiCircuitSize.const_bool _).mono (by simp)
  dec_hasSize _ := (HasMultiCircuitSize.const_bool _).mono (by simp)

private lemma zeroPKE3_isINDCPA : zeroPKE3.IsINDCPA := by
  rw [zeroPKE3.isINDCPA_iff_deterministic]; intro pM pD M D _ _
  have hzero (n : ℕ) : (zeroPKE3.indCPAExpPMF n 0 0 (M n) (D n) true true).toReal -
      (zeroPKE3.indCPAExpPMF n 0 0 (M n) (D n) false true).toReal = 0 := by
    suffices h : zeroPKE3.indCPAExpPMF n 0 0 (M n) (D n) true =
        zeroPKE3.indCPAExpPMF n 0 0 (M n) (D n) false by rw [h, sub_self]
    rw [PKEScheme.indCPAExpPMF_def, PKEScheme.indCPAExpPMF_def]
    refine congrArg (PMF.bind (zeroPKE3.pubKeyPMF n)) (funext fun pk ↦ congrArg (PMF.bind _)
      (funext fun _ ↦ ?_))
    have hct (m₀ m₁) : zeroPKE3.encPMF n pk m₀ = zeroPKE3.encPMF n pk m₁ := by
      rw [PKEScheme.encPMF_def, PKEScheme.encPMF_def]; congr 1; ext r b
      rw [PKEScheme.encFun_def, PKEScheme.encFun_def]; rfl
    dsimp only; rw [Bool.cond_true, Bool.cond_false, hct]
  simp_rw [hzero, abs_zero]; exact IsNegligible.zero

private lemma testBit_zmod5_inj : ∀ x y : ZMod 5,
    (∀ b : Fin 3, Nat.testBit x.val b.val = Nat.testBit y.val b.val) → x = y := by decide

/-- Joint non-vacuity witness over `ZMod 5` with `(nRS, k, u) = (4, 2, 1)` and `|V| = 3`:
realizes all hypotheses of both `lemma1_pkcRSSKA_computationallyIndistinguishable` (for distinct
secrets `0 ≠ 1`) and `lemma1_pkcRSSKA_secret_recovery_advantage` (with injective 3-bit encoding). -/
theorem exists_pkcRSSKA_witness_zmod_five :
    ∃ (pke : PKEScheme) (S : RSEncoding (ZMod 5) 4 2) (shareIdx : Fin 3 → Fin 1 → Fin 4)
      (J : Finset (Fin 4)) (toMsg : ∀ m, ZMod 5 → (Fin (pke.msgLen m) → Bool)),
      pke.IsINDCPA ∧ J.card = 2 - 1 ∧ (∀ m, Function.Injective (toMsg m)) ∧
      (∃ pMsg : Polynomial ℕ, ∀ m, pke.msgLen m ≤ pMsg.eval m) ∧
      ComputationallyIndistinguishable
        (pkcRSSKAViewPMF pke (fun _ ↦ S) shareIdx J toMsg (fun _ ↦ (0 : ZMod 5)))
        (pkcRSSKAViewPMF pke (fun _ ↦ S) shareIdx J toMsg (fun _ ↦ (1 : ZMod 5))) ∧
      (∃ negl : ℕ → ℝ, IsNegligible negl ∧ ∀ m : ℕ,
        (((PMF.uniformFintype (ZMod 5)).bind fun s ↦
          (pkcRSSKAViewPMF pke (fun _ ↦ S) shareIdx J toMsg (fun _ ↦ s) m).map
            fun v ↦ decide ((fun _ _ ↦ false) v = toMsg m s)) true).toReal ≤
          (Fintype.card (ZMod 5) : ℝ)⁻¹ + negl m) := by
  obtain ⟨S⟩ := exists_rsEncoding_of_card_le (F := ZMod 5) (n := 4) (k := 2)
    (by decide) (by decide) (by rw [ZMod.card 5])
  let shareIdx : Fin 3 → Fin 1 → Fin 4 := fun i _ ↦ ⟨i.val, by omega⟩
  let J : Finset (Fin 4) := {3}
  let toMsg : ∀ m, ZMod 5 → (Fin (zeroPKE3.msgLen m) → Bool) := fun _ x b ↦ Nat.testBit x.val b.val
  have hinj : ∀ m, Function.Injective (toMsg m) := fun m x y hxy ↦
    testBit_zmod5_inj x y fun b ↦ congrFun hxy (b.cast (rfl : 3 = zeroPKE3.msgLen m))
  have hmsg : ∃ pMsg : Polynomial ℕ, ∀ m, zeroPKE3.msgLen m ≤ pMsg.eval m :=
    ⟨Polynomial.C 3, fun m ↦ by simp [zeroPKE3]⟩
  have hind := lemma1_pkcRSSKA_computationallyIndistinguishable (pke := zeroPKE3) (fun _ ↦ S)
    shareIdx J toMsg zeroPKE3_isINDCPA (by decide) (by decide) (by simp [J]) (fun _ ↦ 0) (fun _ ↦ 1)
  obtain ⟨negl, hnegl, hbound⟩ := lemma1_pkcRSSKA_secret_recovery_advantage (pke := zeroPKE3)
    (fun _ ↦ S) shareIdx J toMsg zeroPKE3_isINDCPA (by decide) (by decide) (by simp [J]) hinj hmsg 0
    (fun _ _ _ ↦ false) (fun _ ↦ by simpa using HasMultiCircuitSize.const_bool _)
  refine ⟨zeroPKE3, S, shareIdx, J, toMsg, zeroPKE3_isINDCPA, by simp [J], hinj, hmsg, hind,
    negl, hnegl, fun m ↦ ?_⟩
  have hcongr (s : ZMod 5) := pkcRSSKAViewPMF_congr zeroPKE3 (fun _ ↦ S) shareIdx J toMsg
    (m := m) (s₀ := fun _ ↦ s)
    (s₁ := fun n ↦ if h : n = m then cast (congrArg (fun _ ↦ ZMod 5) h.symm) s else 0) (by simp)
  simpa only [hcongr] using hbound m

private def idPKE : PKEScheme where
  pkLen _ := 1; skLen _ := 1; msgLen _ := 1; ctLen _ := 1; kgCoinLen _ := 0; encCoinLen _ := 0
  keyGen _ _ := fun _ ↦ false; enc _ v := fun j ↦ v (.inr (.inl j)); dec _ v := fun j ↦ v (.inr j)
  kgSizePoly := 0; encSizePoly := 0; decSizePoly := 0
  keyGen_hasSize _ := (HasMultiCircuitSize.const_bool _).mono (by simp)
  enc_hasSize _ := (HasMultiCircuitSize.relabel fun j : Fin 1 ↦ Sum.inr (Sum.inl j)).mono (by simp)
  dec_hasSize _ := (HasMultiCircuitSize.relabel fun j : Fin 1 ↦ Sum.inr j).mono (by simp)

private lemma pmf_pi_pure {ι : Type*} [Fintype ι] {α : ι → Type*} (f : ∀ i, α i) :
    PMF.pi (fun i ↦ PMF.pure (f i)) = PMF.pure f := by
  ext g; rw [PMF.pi_apply, PMF.pure_apply]
  by_cases hg : g = f
  · subst hg; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hg
    simp only [hg, ite_false]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Negative separation witness: using a correct yet non-IND-CPA public-key encryption scheme
(`IsCorrect`, `¬ IsINDCPA`) in `pkcRSSKAViewPMF` fails computational indistinguishability. -/
theorem exists_correct_nonINDCPA_pkcRSSKA_distinguishable :
    ∃ (pke : PKEScheme) (S : RSEncoding (ZMod 5) 2 1) (shareIdx : Fin 1 → Fin 1 → Fin 2)
      (J : Finset (Fin 2)) (toMsg : ∀ m, ZMod 5 → (Fin (pke.msgLen m) → Bool)),
      pke.IsCorrect ∧ ¬ pke.IsINDCPA ∧ J.card = 1 - 1 ∧
      ¬ ComputationallyIndistinguishable
        (pkcRSSKAViewPMF pke (fun _ ↦ S) shareIdx J toMsg (fun _ ↦ (0 : ZMod 5)))
        (pkcRSSKAViewPMF pke (fun _ ↦ S) shareIdx J toMsg (fun _ ↦ (1 : ZMod 5))) := by
  obtain ⟨S⟩ := exists_rsEncoding_of_card_le (F := ZMod 5) (n := 2) (k := 1)
    (by decide) (by decide) (by rw [ZMod.card 5]; decide)
  let shareIdx : Fin 1 → Fin 1 → Fin 2 := fun _ _ ↦ 0
  let J : Finset (Fin 2) := ∅
  let toMsg : ∀ m, ZMod 5 → (Fin (idPKE.msgLen m) → Bool) := fun _ x _ ↦ decide (x = 0)
  let bit0 (m : ℕ) : PKCViewBit (Fin 1) 2 1 idPKE J m :=
    (pkcViewBitEquiv (Fin 1) 2 1 idPKE J m).symm (.inr (.inl ((0, 0), ⟨0, by simp [idPKE]⟩)))
  let D (m : ℕ) (v : PKCViewBit (Fin 1) 2 1 idPKE J m → Bool) : Bool := v (bit0 m)
  have hnot : ¬ ComputationallyIndistinguishable
      (pkcRSSKAViewPMF idPKE (fun _ ↦ S) shareIdx J toMsg (fun _ ↦ (0 : ZMod 5)))
      (pkcRSSKAViewPMF idPKE (fun _ ↦ S) shareIdx J toMsg (fun _ ↦ (1 : ZMod 5))) := by
    refine not_computationallyIndistinguishable_of_distinguisher 0 D
      (fun m ↦ ⟨Circuit.var (bit0 m), by simp, fun _ ↦ rfl⟩) ?_
    rw [show (fun m ↦ distinguishingAdvantage
        (pkcRSSKAViewPMF idPKE (fun _ ↦ S) shareIdx J toMsg (fun _ ↦ (0 : ZMod 5)) m)
        (pkcRSSKAViewPMF idPKE (fun _ ↦ S) shareIdx J toMsg (fun _ ↦ (1 : ZMod 5)) m) (D m)) =
        fun _ ↦ (1 : ℝ) from funext fun m ↦ ?_]
    · exact not_isNegligible_const_of_ne_zero one_ne_zero
    have hmap (s : ZMod 5) :
        (pkcRSSKAViewPMF idPKE (fun _ ↦ S) shareIdx J toMsg (fun _ ↦ s) m).map (D m) =
          PMF.pure (decide ((S.v 0 : ZMod 5) * s = 0)) := by
      rw [pkcRSSKAViewPMF_def, PMF.map_bind]; simp_rw [PMF.map_bind, PMF.map_comp]
      have henc (pk : Fin 1 → Fin (idPKE.pkLen m) → Bool) (a : Fin (1 - 1) → ZMod 5)
          (p : Fin 1 × Fin 1) :
          idPKE.encPMF m (pk p.1) (toMsg m (S.encode s a (shareIdx p.1 p.2))) =
            PMF.pure (fun _ : Fin (idPKE.ctLen m) ↦
              decide (S.encode s a (shareIdx p.1 p.2) = 0)) := by
        rw [PKEScheme.encPMF_def, show idPKE.encFun m (pk p.1)
            (toMsg m (S.encode s a (shareIdx p.1 p.2))) = Function.const _
            (fun _ ↦ decide (S.encode s a (shareIdx p.1 p.2) = 0)) by
              ext r b; rw [PKEScheme.encFun_def]; rfl, PMF.map_const]
      simp_rw [henc, pmf_pi_pure, PMF.pure_map]
      have hval (a : Fin (1 - 1) → ZMod 5) (pk : Fin 1 → Fin (idPKE.pkLen m) → Bool) :
          D m (pkcViewPack pk (fun i r _ ↦ decide (S.encode s a (shareIdx (i, r).1 (i, r).2) = 0))
            (fun j ↦ toMsg m (S.encode s a j.1))) = decide ((S.v 0 : ZMod 5) * s = 0) := by
        dsimp only [D, bit0]; rw [pkcViewPack_symm_ct, RSEncoding.encode_def]
        simp [shareIdx, RSEncoding.eval_messagePoly]
      simp_rw [Function.comp_def, hval, PMF.bind_const]
    rw [distinguishingAdvantage_def, hmap 0, hmap 1]; simp [mul_zero, mul_one, (S.v 0).ne_zero]
  have hcorr : idPKE.IsCorrect := by
    rw [PKEScheme.isCorrect_def]; exact fun _ _ _ _ ↦ by
      rw [PKEScheme.decFun_def, PKEScheme.encFun_def]; rfl
  exact ⟨idPKE, S, shareIdx, J, toMsg, hcorr, fun hsec ↦ hnot
    (lemma1_pkcRSSKA_computationallyIndistinguishable (pke := idPKE) (fun _ ↦ S) shareIdx J toMsg
      hsec (by decide) (by decide) rfl (fun _ ↦ 0) (fun _ ↦ 1)), rfl, hnot⟩

end ConcreteWitness

end Papers.arxiv_2512_18025

end
