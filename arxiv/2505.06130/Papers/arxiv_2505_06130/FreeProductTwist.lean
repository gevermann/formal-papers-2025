module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Heus, "Powers of commutators in infinite
   groups", arXiv:2505.06130 (v1), https://arxiv.org/abs/2505.06130. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06130.FreeProductCancel

import Mathlib.Algebra.Group.Int.TypeTags

/-!
# Length-Preserving Automorphisms and Eliminating $b$ in $G * \mathbb{Z}$

This module constructs the twisting automorphism $\psi = \mathrm{twistAut}\ \varphi\ p$ of
$G * \langle b \rangle$ (modeled as `G ∗ Multiplicative ℤ`) restricting to $\varphi \in
\mathrm{Aut}(G)$ on $G$ and sending $b \mapsto p b$, computes its explicit action on reduced words,
proves length preservation, and eliminates $b$ from the conjugacy equation
$\psi(v) v^{-1} = {}^w q$, following Sections 5 and 6 of Daan Heus, *Powers of commutators in
infinite groups* (`arXiv:2505.06130v1`).

## Main declarations

- `Papers.«arxiv-2505.06130».twistHom`, `Papers.«arxiv-2505.06130».twistAut`,
  `Papers.«arxiv-2505.06130».twistHom_unique`, `Papers.«arxiv-2505.06130».twistAut_unique`,
  `Papers.«arxiv-2505.06130».existsUnique_twistAut`: existence and uniqueness of the automorphism
  $\psi$ restricting to $\varphi$ on $G$ and sending $b \mapsto p b$.
- `Papers.«arxiv-2505.06130».pSign`, `Papers.«arxiv-2505.06130».AltWord.twistTail`,
  `Papers.«arxiv-2505.06130».twistWord`, `Papers.«arxiv-2505.06130».toReducedWord_twistAut`,
  `Papers.«arxiv-2505.06130».wordLength_twistAut`: explicit reduced word of $\psi(v)$, letter-wise
  formulas, and length preservation.
- `Papers.«arxiv-2505.06130».exists_twistAut_mul_inv_eq_conj_iff`: elimination of $b$ from the
  equation $\psi(v) v^{-1} = {}^w q$.

## Source correspondence

Corresponds to `main.tex` (`lines 685–726`):
- Unique automorphism (`line 685`): `twistAut`, `twistAut_unique`, `existsUnique_twistAut`
- `\ref{Proposition: reduced word of tau(v)}` (`lines 687–706`): `pSign`, `twistWord`,
  `toReducedWord_twistAut`, `wordLength_twistAut`, `evenLetter_twistWord_of_len_zero`,
  `evenLetter_twistWord_zero`, `evenLetter_twistWord_mid`, `evenLetter_twistWord_last`,
  `oddSign_twistWord`, `evenLetter_twistWord_cases`
- `\ref{Proposition: elliminating b v2}` (`lines 708–726`):
  `exists_twistAut_mul_inv_eq_conj_iff`
-/

@[expose] public section

namespace Papers.arxiv_2505_06130

open Monoid.Coprod

/-! ### Twisting automorphisms of $G * \mathbb{Z}$ and Proposition `reduced word of tau(v)` -/

section TwistAut

variable {G : Type*} [Group G]

/-- The endomorphism of `G ∗ Multiplicative ℤ` restricting to `φ` on `G` and sending
`bElem ↦ inl p * bElem`. -/
def twistHom (φ : G ≃* G) (p : G) : (G ∗ Multiplicative ℤ) →* (G ∗ Multiplicative ℤ) :=
  lift (inl.comp φ.toMonoidHom) (zpowersHom (G ∗ Multiplicative ℤ) (inl p * bElem))

/-- Definitional unfolding of `twistHom`. -/
lemma twistHom_def (φ : G ≃* G) (p : G) :
    twistHom φ p =
      lift (inl.comp φ.toMonoidHom) (zpowersHom (G ∗ Multiplicative ℤ) (inl p * bElem)) := rfl

@[simp] lemma twistHom_apply_inl (φ : G ≃* G) (p x : G) : twistHom φ p (inl x) = inl (φ x) := rfl
@[simp] lemma twistHom_apply_bElem (φ : G ≃* G) (p : G) :
    twistHom φ p bElem = inl p * bElem := by simp [twistHom_def, bElem_def, bGen_def]

lemma twistHom_comp_inverse (φ : G ≃* G) (p : G) :
    (twistHom φ p).comp (twistHom φ.symm (φ.symm p⁻¹)) =
      MonoidHom.id (G ∗ Multiplicative ℤ) := by
  apply hom_ext
  · ext x; simp
  · apply MonoidHom.ext_mint
    change twistHom φ p (twistHom φ.symm (φ.symm p⁻¹) bElem) = bElem
    rw [twistHom_apply_bElem, map_mul, twistHom_apply_inl, twistHom_apply_bElem]
    simp [← mul_assoc]

/-- The unique automorphism of `G ∗ Multiplicative ℤ` restricting to `φ` on `G` and sending
`bElem ↦ inl p * bElem`. -/
def twistAut (φ : G ≃* G) (p : G) : (G ∗ Multiplicative ℤ) ≃* (G ∗ Multiplicative ℤ) :=
  MonoidHom.toMulEquiv (twistHom φ p) (twistHom φ.symm (φ.symm p⁻¹))
    (by simpa using twistHom_comp_inverse φ.symm (φ.symm p⁻¹)) (twistHom_comp_inverse φ p)

/-- Definitional unfolding of `twistAut`. -/
lemma twistAut_def (φ : G ≃* G) (p : G) :
    twistAut φ p =
      MonoidHom.toMulEquiv (twistHom φ p) (twistHom φ.symm (φ.symm p⁻¹))
        (by simpa using twistHom_comp_inverse φ.symm (φ.symm p⁻¹))
        (twistHom_comp_inverse φ p) := rfl

@[simp] lemma twistAut_apply_inl (φ : G ≃* G) (p x : G) :
    twistAut φ p (inl x) = inl (φ x) := rfl
@[simp] lemma twistAut_apply_bElem (φ : G ≃* G) (p : G) :
    twistAut φ p bElem = inl p * bElem := twistHom_apply_bElem φ p

lemma twistAut_symm_eq (φ : G ≃* G) (p : G) :
    (twistAut φ p).symm = twistAut φ.symm (φ.symm p⁻¹) := by ext v; rfl

/-- Uniqueness of a monoid endomorphism restricting to `φ` on `G` and `bElem ↦ inl p * bElem`. -/
theorem twistHom_unique {φ : G ≃* G} {p : G}
    {ψ : (G ∗ Multiplicative ℤ) →* (G ∗ Multiplicative ℤ)}
    (hG : ∀ x : G, ψ (inl x) = inl (φ x)) (hb : ψ bElem = inl p * bElem) :
    ψ = twistHom φ p := by
  apply hom_ext
  · ext x; exact hG x
  · apply MonoidHom.ext_mint
    change ψ bElem = twistHom φ p bElem; rw [hb, twistHom_apply_bElem]

/-- Uniqueness of the automorphism `twistAut φ p`. -/
theorem twistAut_unique {φ : G ≃* G} {p : G}
    {ψ : (G ∗ Multiplicative ℤ) ≃* (G ∗ Multiplicative ℤ)}
    (hG : ∀ x : G, ψ (inl x) = inl (φ x)) (hb : ψ bElem = inl p * bElem) :
    ψ = twistAut φ p := by
  ext v; exact DFunLike.congr_fun (twistHom_unique (ψ := ψ.toMonoidHom) hG hb) v

/-- Existence and uniqueness of `twistAut φ p`. -/
theorem existsUnique_twistAut (φ : G ≃* G) (p : G) :
    ∃! ψ : (G ∗ Multiplicative ℤ) ≃* (G ∗ Multiplicative ℤ),
      (∀ x : G, ψ (inl x) = inl (φ x)) ∧ ψ bElem = inl p * bElem :=
  ⟨twistAut φ p, ⟨twistAut_apply_inl φ p, twistAut_apply_bElem φ p⟩,
    fun _ ⟨hG, hb⟩ ↦ twistAut_unique hG hb⟩

/-- The element $p_\varepsilon \in G$: $p$ for $\varepsilon = +1$ (`true`) and $1$ for
$\varepsilon = -1$ (`false`). -/
def pSign (p : G) (ε : Bool) : G := cond ε p 1

/-- Definitional unfolding of `pSign`. -/
lemma pSign_def (p : G) (ε : Bool) : pSign p ε = cond ε p 1 := rfl

@[simp] lemma pSign_true (p : G) : pSign p true = p := rfl
@[simp] lemma pSign_false (p : G) : pSign p false = 1 := rfl

lemma twistAut_apply_bSign (φ : G ≃* G) (p : G) (ε : Bool) :
    twistAut φ p (bSign ε) = inl (pSign p ε) * bSign ε * inl (pSign p (!ε))⁻¹ := by
  cases ε <;> simp

/-- Action of `twistAut φ p` on the tail list of a reduced word. -/
def AltWord.twistTail (φ : G ≃* G) (p : G) : List (Bool × G) → List (Bool × G)
  | [] => []
  | [(ε, g)] => [(ε, (pSign p (!ε))⁻¹ * φ g)]
  | (ε₁, g) :: (ε₂, g') :: rest =>
    (ε₁, (pSign p (!ε₁))⁻¹ * φ g * pSign p ε₂) :: AltWord.twistTail φ p ((ε₂, g') :: rest)

private lemma twistTail_length (φ : G ≃* G) (p : G) :
    ∀ l : List (Bool × G), (AltWord.twistTail φ p l).length = l.length
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by simp [AltWord.twistTail, twistTail_length φ p (b :: rest)]

private lemma twistTail_cancel_eq (φ : G ≃* G) (p : G) {ε₁ ε₂ : Bool} {g : G}
    (h1 : (pSign p (!ε₁))⁻¹ * φ g * pSign p ε₂ = 1) (hsign : ε₁ = !ε₂) : g = 1 := by
  subst hsign
  have h1' : (pSign p ε₂)⁻¹ * φ g * pSign p ε₂ = 1 := by simpa using h1
  have h2 : φ g = 1 := by
    simpa [mul_assoc] using congrArg (fun x ↦ pSign p ε₂ * x * (pSign p ε₂)⁻¹) h1'
  exact φ.injective (by simpa using h2)

/-- Reducedness of tails is preserved under `AltWord.twistTail`. -/
theorem AltWord.twistTail_isReduced (φ : G ≃* G) (p : G) :
    ∀ {l : List (Bool × G)}, l.IsChain (fun a c ↦ ¬ (a.2 = 1 ∧ a.1 = !c.1)) →
      (AltWord.twistTail φ p l).IsChain (fun a c ↦ ¬ (a.2 = 1 ∧ a.1 = !c.1))
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | (ε₁, g) :: (ε₂, g') :: rest, hl => by
    rw [List.isChain_cons_cons] at hl
    have iht := AltWord.twistTail_isReduced φ p hl.2
    cases rest with
    | nil =>
      rw [AltWord.twistTail, AltWord.twistTail, List.isChain_cons_cons]
      exact ⟨fun ⟨h1, hsign⟩ ↦ hl.1 ⟨twistTail_cancel_eq φ p h1 hsign, hsign⟩, iht⟩
    | cons c rest' =>
      rw [AltWord.twistTail, AltWord.twistTail, List.isChain_cons_cons]
      exact ⟨fun ⟨h1, hsign⟩ ↦ hl.1 ⟨twistTail_cancel_eq φ p h1 hsign, hsign⟩, iht⟩

private lemma twistTail_eval (φ : G ≃* G) (p : G) (ε : Bool) (g : G) (rest : List (Bool × G)) :
    inl (pSign p ε) * AltWord.evalTail (AltWord.twistTail φ p ((ε, g) :: rest)) =
      twistAut φ p (AltWord.evalTail ((ε, g) :: rest)) := by
  induction rest generalizing ε g with
  | nil =>
    simp only [AltWord.twistTail, AltWord.evalTail_cons, AltWord.evalTail_nil, mul_one,
      map_mul, twistAut_apply_inl, twistAut_apply_bSign, map_inv, mul_assoc]
  | cons p' rest' ih =>
    rcases p' with ⟨ε₂, g'⟩
    have ihr := ih ε₂ g'
    simp only [AltWord.twistTail, AltWord.evalTail_cons, map_mul, twistAut_apply_bSign,
      twistAut_apply_inl, mul_assoc] at ihr ⊢
    rw [← ihr]

private lemma twistTail_oddSign (φ : G ≃* G) (p : G) :
    ∀ (l : List (Bool × G)) {i : ℕ}, i < l.length →
      ((AltWord.twistTail φ p l)[i]?.map Prod.fst).getD true = (l[i]?.map Prod.fst).getD true
  | [], _, hi => by simp at hi
  | [(_, _)], i, hi => by
    obtain rfl : i = 0 := by simp at hi; omega
    simp [AltWord.twistTail]
  | (_, _) :: _ :: _, 0, _ => rfl
  | (_, _) :: (ε₂, g') :: rest, k + 1, hi => by
    have hk : k < ((ε₂, g') :: rest).length := by simpa using hi
    simpa [AltWord.twistTail] using twistTail_oddSign φ p ((ε₂, g') :: rest) hk

private lemma twistTail_evenLetter_mid (φ : G ≃* G) (p : G) :
    ∀ (l : List (Bool × G)) {k : ℕ}, k + 1 < l.length →
      ((AltWord.twistTail φ p l)[k]?.map Prod.snd).getD 1 =
        (pSign p (!((l[k]?.map Prod.fst).getD true)))⁻¹ *
          φ ((l[k]?.map Prod.snd).getD 1) *
          pSign p ((l[k + 1]?.map Prod.fst).getD true)
  | [], _, hk => by simp at hk
  | [_], _, hk => by simp at hk
  | (_, _) :: (_, _) :: _, 0, _ => by simp [AltWord.twistTail]
  | (_, _) :: (ε', g') :: rest, k' + 1, hk => by
    have hk' : k' + 1 < ((ε', g') :: rest).length := by simpa using hk
    simpa [AltWord.twistTail] using twistTail_evenLetter_mid φ p ((ε', g') :: rest) hk'

private lemma twistTail_evenLetter_last (φ : G ≃* G) (p : G) :
    ∀ (l : List (Bool × G)), l ≠ [] →
      ((AltWord.twistTail φ p l)[l.length - 1]?.map Prod.snd).getD 1 =
        (pSign p (!((l[l.length - 1]?.map Prod.fst).getD true)))⁻¹ *
          φ ((l[l.length - 1]?.map Prod.snd).getD 1)
  | [], hne => absurd rfl hne
  | [(_, _)], _ => by simp [AltWord.twistTail]
  | (ε, g) :: (ε', g') :: rest, _ => by
    have ih' := twistTail_evenLetter_last φ p ((ε', g') :: rest) (List.cons_ne_nil _ _)
    have hlen : ((ε, g) :: (ε', g') :: rest).length - 1 =
        (((ε', g') :: rest).length - 1) + 1 := by simp
    rw [hlen]; simpa [AltWord.twistTail] using ih'

/-- The explicit image reduced word of `w : ReducedWord G` under `twistAut φ p`
(`Proposition: reduced word of tau(v)`), handling both `w.len = 0` and `1 ≤ w.len`. -/
def twistWord (φ : G ≃* G) (p : G) (w : ReducedWord G) : ReducedWord G :=
  match w with
  | ⟨⟨v₀, []⟩, _⟩ => ⟨⟨φ v₀, []⟩, List.isChain_nil⟩
  | ⟨⟨v₀, (ε₁, g) :: rest⟩, hred⟩ =>
    ⟨⟨φ v₀ * pSign p ε₁, AltWord.twistTail φ p ((ε₁, g) :: rest)⟩,
      AltWord.twistTail_isReduced φ p hred⟩

/-- Definitional unfolding of `twistWord`. -/
lemma twistWord_def (φ : G ≃* G) (p : G) (w : ReducedWord G) :
    twistWord φ p w = match w with
      | ⟨⟨v₀, []⟩, _⟩ => ⟨⟨φ v₀, []⟩, List.isChain_nil⟩
      | ⟨⟨v₀, (ε₁, g) :: rest⟩, hred⟩ =>
        ⟨⟨φ v₀ * pSign p ε₁, AltWord.twistTail φ p ((ε₁, g) :: rest)⟩,
          AltWord.twistTail_isReduced φ p hred⟩ := rfl

/-- `twistWord φ p` preserves reduced word length. -/
@[simp] theorem len_twistWord (φ : G ≃* G) (p : G) (w : ReducedWord G) :
    (twistWord φ p w).len = w.len := by
  rcases w with ⟨⟨v₀, l⟩, _⟩
  cases l with
  | nil => rfl
  | cons q rest =>
    rcases q with ⟨ε₁, g⟩
    simpa [twistWord_def, ReducedWord.len_def] using twistTail_length φ p ((ε₁, g) :: rest)

/-- Evaluating `twistWord φ p w` equals `twistAut φ p w.eval`. -/
@[simp] theorem eval_twistWord (φ : G ≃* G) (p : G) (w : ReducedWord G) :
    (twistWord φ p w).eval = twistAut φ p w.eval := by
  rcases w with ⟨⟨v₀, l⟩, _⟩
  cases l with
  | nil => simp [twistWord_def, ReducedWord.eval_def]
  | cons q rest =>
    rcases q with ⟨ε₁, g⟩
    simp only [twistWord_def, ReducedWord.eval_def, AltWord.eval_mk]
    rw [map_mul, mul_assoc, twistTail_eval, ← twistAut_apply_inl φ p v₀, ← map_mul]

/-- The reduced word of `twistAut φ p v` is `twistWord φ p (toReducedWord v)`. -/
@[simp] theorem toReducedWord_twistAut (φ : G ≃* G) (p : G) (v : G ∗ Multiplicative ℤ) :
    toReducedWord (twistAut φ p v) = twistWord φ p (toReducedWord v) := by
  apply ReducedWord.eval_injective; rw [eval_toReducedWord, eval_twistWord, eval_toReducedWord]

/-- Proposition `reduced word of tau(v)` (length preservation):
`wordLength (twistAut φ p v) = wordLength v` for all `v : G ∗ Multiplicative ℤ`. -/
@[simp] theorem wordLength_twistAut (φ : G ≃* G) (p : G) (v : G ∗ Multiplicative ℤ) :
    wordLength (twistAut φ p v) = wordLength v := by simp [wordLength_def]

lemma evenLetter_twistWord_of_len_zero (φ : G ≃* G) (p : G) {w : ReducedWord G}
    (hw : w.len = 0) : (twistWord φ p w).evenLetter 0 = φ (w.evenLetter 0) := by
  rcases w with ⟨⟨v₀, l⟩, _⟩
  cases l with | nil => rfl | cons _ _ => simp [ReducedWord.len_def] at hw

lemma evenLetter_twistWord_zero (φ : G ≃* G) (p : G) {w : ReducedWord G} (hw : 1 ≤ w.len) :
    (twistWord φ p w).evenLetter 0 = φ (w.evenLetter 0) * pSign p (w.oddSign 0) := by
  rcases w with ⟨⟨v₀, l⟩, _⟩
  cases l with
  | nil => simp [ReducedWord.len_def] at hw
  | cons q rest =>
    rcases q with ⟨ε₁, g⟩; simp [twistWord_def, ReducedWord.oddSign_def, AltWord.oddSign_def]

lemma evenLetter_twistWord_mid (φ : G ≃* G) (p : G) {w : ReducedWord G}
    {i : ℕ} (hi0 : 0 < i) (his : i < w.len) :
    (twistWord φ p w).evenLetter i =
      (pSign p (!(w.oddSign (i - 1))))⁻¹ * φ (w.evenLetter i) * pSign p (w.oddSign i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi0
  rcases w with ⟨⟨v₀, l⟩, _⟩
  cases l with
  | nil => simp [ReducedWord.len_def] at his
  | cons q rest =>
    rcases q with ⟨ε₁, g⟩
    have hk : k + 1 < ((ε₁, g) :: rest).length := by simpa [ReducedWord.len_def] using his
    simp only [twistWord_def, ReducedWord.evenLetter_def, AltWord.evenLetter_succ,
      ReducedWord.oddSign_def, AltWord.oddSign_def, Nat.add_sub_cancel]
    exact twistTail_evenLetter_mid φ p ((ε₁, g) :: rest) hk

lemma evenLetter_twistWord_last (φ : G ≃* G) (p : G) {w : ReducedWord G} (hw : 1 ≤ w.len) :
    (twistWord φ p w).evenLetter w.len =
      (pSign p (!(w.oddSign (w.len - 1))))⁻¹ * φ (w.evenLetter w.len) := by
  rcases w with ⟨⟨v₀, l⟩, hred⟩
  cases l with
  | nil => simp [ReducedWord.len_def] at hw
  | cons q rest =>
    rcases q with ⟨ε₁, g⟩
    have hlen1 : (ReducedWord.len ⟨⟨v₀, (ε₁, g) :: rest⟩, hred⟩) =
        ((ε₁, g) :: rest).length - 1 + 1 := by simp [ReducedWord.len_def]
    conv_lhs => rw [hlen1]
    simp only [twistWord_def, ReducedWord.evenLetter_def, AltWord.evenLetter_succ,
      ReducedWord.oddSign_def, AltWord.oddSign_def, ReducedWord.len_def]
    rw [twistTail_evenLetter_last φ p ((ε₁, g) :: rest) (List.cons_ne_nil _ _)]
    conv_rhs => rw [show ((ε₁, g) :: rest).length = (((ε₁, g) :: rest).length - 1) + 1 by simp]
    rfl

lemma oddSign_twistWord (φ : G ≃* G) (p : G) (w : ReducedWord G) {i : ℕ} (hi : i < w.len) :
    (twistWord φ p w).oddSign i = w.oddSign i := by
  rcases w with ⟨⟨v₀, l⟩, _⟩
  cases l with
  | nil => simp [ReducedWord.len_def] at hi
  | cons q rest =>
    rcases q with ⟨ε₁, g⟩
    have hi' : i < ((ε₁, g) :: rest).length := by simpa [ReducedWord.len_def] using hi
    simp only [twistWord_def, ReducedWord.oddSign_def, AltWord.oddSign_def]
    exact twistTail_oddSign φ p ((ε₁, g) :: rest) hi'

lemma evenLetter_twistWord_cases (φ : G ≃* G) (p : G) (w : ReducedWord G)
    {t : ℕ} (ht : t ≤ w.len) :
    (twistWord φ p w).evenLetter t = φ (w.evenLetter t) ∨
      (twistWord φ p w).evenLetter t = φ (w.evenLetter t) * p ∨
      (twistWord φ p w).evenLetter t = p⁻¹ * φ (w.evenLetter t) ∨
      (twistWord φ p w).evenLetter t = p⁻¹ * φ (w.evenLetter t) * p := by
  rcases Nat.eq_zero_or_pos w.len with hs0 | hspos
  · obtain rfl : t = 0 := by omega
    exact Or.inl (evenLetter_twistWord_of_len_zero φ p hs0)
  · rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · subst ht0; rw [evenLetter_twistWord_zero φ p hspos]; cases w.oddSign 0 <;> simp
    · rcases eq_or_lt_of_le ht with rfl | htlt
      · rw [evenLetter_twistWord_last φ p hspos]; cases w.oddSign (w.len - 1) <;> simp
      · rw [evenLetter_twistWord_mid φ p htpos htlt]
        cases w.oddSign (t - 1) <;> cases w.oddSign t <;> simp

end TwistAut

/-! ### Proposition `elliminating b v2` -/

section EliminatingB

variable {G : Type*} [Group G]

private def appendG (w : ReducedWord G) (q : G) : ReducedWord G :=
  ⟨joinWords w ⟨⟨q, []⟩, List.isChain_nil⟩, by rw [joinWords_isReduced_iff]; right; left; rfl⟩

private lemma conj_reduced_of_ne_one (w : ReducedWord G) {q : G} (hq : q ≠ 1) :
    (joinWords (appendG w q) w.inv).IsReduced := by
  rw [joinWords_isReduced_iff]; right; right; rintro ⟨hev, _⟩
  have hlen : (appendG w q).len = w.len := by simp [appendG, ReducedWord.len_def, len_joinWords]
  have hev_last : (appendG w q).evenLetter w.len = w.evenLetter w.len * q := by
    simp [appendG, ReducedWord.evenLetter_def]
  rw [hlen, hev_last, ← ReducedWord.evenLetter_zero w.inv,
    ReducedWord.evenLetter_inv _ (Nat.zero_le _), Nat.sub_zero] at hev
  have hq1 : q = 1 := by
    simpa [mul_assoc] using
      congrArg (fun z ↦ (w.evenLetter w.len)⁻¹ * z * w.evenLetter w.len) hev
  exact hq hq1

/-- Proposition `elliminating b v2`: for $\varphi \in \mathrm{Aut}(G)$ and $p, q \in G$, the
equation $\psi(v) v^{-1} = w q w^{-1}$ has a solution $v, w \in G * \langle b \rangle$ if and
only if at least one of $\varphi(x) x^{-1} = {}^y q$, $\varphi(x) p x^{-1} = {}^y q$,
$p^{-1} \varphi(x) x^{-1} = {}^y q$, or $p^{-1} \varphi(x) p x^{-1} = {}^y q$ has a solution
$x, y \in G$. -/
theorem exists_twistAut_mul_inv_eq_conj_iff (φ : G ≃* G) (p q : G) :
    (∃ v w : G ∗ Multiplicative ℤ, twistAut φ p v * v⁻¹ = w * inl q * w⁻¹) ↔
      (∃ x y : G,
        φ x * x⁻¹ = y * q * y⁻¹ ∨ φ x * p * x⁻¹ = y * q * y⁻¹ ∨
        p⁻¹ * φ x * x⁻¹ = y * q * y⁻¹ ∨ p⁻¹ * φ x * p * x⁻¹ = y * q * y⁻¹) := by
  constructor
  · rintro ⟨v, w, hvw⟩
    by_cases hq : q = 1
    · exact ⟨1, 1, Or.inl (by simp [hq])⟩
    · set vR := toReducedWord v; set wR := toReducedWord w
      set uR := toReducedWord (twistAut φ p v)
      have huR : uR = twistWord φ p vR := toReducedWord_twistAut φ p v
      have hslen : uR.len = vR.len := by rw [huR, len_twistWord]
      set t := wR.len
      set wqWord : ReducedWord G :=
        ⟨joinWords (appendG wR q) wR.inv, conj_reduced_of_ne_one wR hq⟩
      have hwR : wR.eval = w := eval_toReducedWord w
      have ha : (appendG wR q).eval = w * inl q := by
        change (joinWords wR _).eval = _
        rw [eval_joinWords, hwR]
        simp [ReducedWord.eval_def]
      have hwq_eval : wqWord.eval = w * inl q * w⁻¹ := by
        change (joinWords (appendG wR q) wR.inv).eval = _
        rw [eval_joinWords, ReducedWord.eval_inv, ha, hwR, mul_assoc]
      have hwq_toRed : toReducedWord (w * inl q * w⁻¹) = wqWord := by
        rw [← hwq_eval, toReducedWord_eval]
      have hlen_a : (appendG wR q).len = t := by
        simp [appendG, ReducedWord.len_def, len_joinWords, t]
      have hwq_len : wordLength (w * inl q * w⁻¹) = 2 * t := by
        rw [wordLength_def, hwq_toRed, ReducedWord.len_def, len_joinWords, hlen_a,
          ReducedWord.len_inv]; omega
      have hwq_mid : wqWord.evenLetter t = wR.evenLetter t * q * (wR.evenLetter t)⁻¹ := by
        have ha_last : (appendG wR q).evenLetter t = wR.evenLetter t * q := by
          simp [appendG, ReducedWord.evenLetter_def, t]
        change (joinWords (appendG wR q) wR.inv).evenLetter t = _
        rw [← hlen_a, evenLetter_joinWords_junction, hlen_a, ha_last,
          ← ReducedWord.evenLetter_zero wR.inv, ReducedWord.evenLetter_inv _ (Nat.zero_le _),
          Nat.sub_zero]
      rcases middle_letters (twistAut φ p v) v with ⟨n, hn_le, hn_red, _, hred_eq, hlen_eq⟩
      have hns : n ≤ vR.len := le_trans hn_le (min_le_right _ _)
      have hlen_lhs : wordLength (twistAut φ p v * v⁻¹) = 2 * (vR.len - n) := by
        rw [hlen_eq, wordLength_def, wordLength_def]
        change uR.len + vR.len - 2 * n = 2 * (vR.len - n); rw [hslen]; omega
      have hlen_both := congrArg wordLength hvw
      rw [hlen_lhs, hwq_len] at hlen_both
      have hsn : vR.len - n = t := by omega
      have ht_le : t ≤ vR.len := by omega
      have hred_both : toReducedWord (twistAut φ p v * v⁻¹) = wqWord := by rw [hvw, hwq_toRed]
      rw [hred_eq] at hred_both
      have hev_eq : (truncJoin uR vR n).evenLetter t = wqWord.evenLetter t := by
        simpa [ReducedWord.evenLetter_def, huR] using
          congrArg (fun z : ReducedWord G ↦ z.evenLetter t) hred_both
      have htrunc_mid :
          (truncJoin uR vR n).evenLetter t = uR.evenLetter t * (vR.evenLetter t)⁻¹ := by
        have hus : uR.len - n = t := by rw [hslen, hsn]
        rw [← hus, evenLetter_truncJoin_middle uR vR n, hus, hsn]
      rw [htrunc_mid, hwq_mid] at hev_eq
      refine ⟨vR.evenLetter t, wR.evenLetter t, ?_⟩
      have hcases := evenLetter_twistWord_cases φ p vR ht_le
      rw [← huR] at hcases
      rcases hcases with h1 | h2 | h3 | h4
      · exact Or.inl (by rw [← h1, hev_eq])
      · exact Or.inr (Or.inl (by rw [← h2, hev_eq]))
      · exact Or.inr (Or.inr (Or.inl (by rw [← h3, hev_eq])))
      · exact Or.inr (Or.inr (Or.inr (by rw [← h4, hev_eq])))
  · rintro ⟨x, y, h1 | h2 | h3 | h4⟩
    · exact ⟨inl x, inl y, by simp only [twistAut_apply_inl, ← map_inv, ← map_mul, h1]⟩
    · refine ⟨inl x * bElem, inl y, ?_⟩
      simp only [map_mul, twistAut_apply_inl, twistAut_apply_bElem, mul_inv_rev, ← mul_assoc]
      rw [mul_assoc (inl (φ x) * inl p) bElem bElem⁻¹, mul_inv_cancel, mul_one,
        ← map_inv, ← map_mul, ← map_mul, h2, map_mul, map_mul, map_inv]
    · refine ⟨bElem⁻¹ * inl x, bElem⁻¹ * inl y, ?_⟩
      simp only [map_mul, map_inv, twistAut_apply_bElem, twistAut_apply_inl, mul_inv_rev, inv_inv]
      have hlhs : bElem⁻¹ * (inl p)⁻¹ * inl (φ x) * ((inl x)⁻¹ * bElem) =
          bElem⁻¹ * inl (p⁻¹ * φ x * x⁻¹) * bElem := by simp only [map_mul, map_inv, mul_assoc]
      have hrhs : bElem⁻¹ * inl y * inl q * ((inl y)⁻¹ * bElem) =
          bElem⁻¹ * inl (y * q * y⁻¹) * bElem := by simp only [map_mul, map_inv, mul_assoc]
      rw [hlhs, hrhs, h3]
    · refine ⟨bElem⁻¹ * inl x * bElem, bElem⁻¹ * inl y, ?_⟩
      simp only [map_mul, map_inv, twistAut_apply_bElem, twistAut_apply_inl, mul_inv_rev, inv_inv]
      have hlhs : bElem⁻¹ * (inl p)⁻¹ * inl (φ x) * (inl p * bElem) *
          (bElem⁻¹ * ((inl x)⁻¹ * bElem)) =
          bElem⁻¹ * inl (p⁻¹ * φ x * p * x⁻¹) * bElem := by
        simp only [← mul_assoc]; rw [mul_assoc _ bElem bElem⁻¹, mul_inv_cancel, mul_one]
        simp only [map_mul, map_inv, mul_assoc]
      have hrhs : bElem⁻¹ * inl y * inl q * ((inl y)⁻¹ * bElem) =
          bElem⁻¹ * inl (y * q * y⁻¹) * bElem := by simp only [map_mul, map_inv, mul_assoc]
      rw [hlhs, hrhs, h4]

end EliminatingB

end Papers.arxiv_2505_06130
end
