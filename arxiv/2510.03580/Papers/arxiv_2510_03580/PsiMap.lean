module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Burnham-Schmidt, Nicolle González,
   "Pinnacles for complex reflection groups", arXiv:2510.03580,
   https://arxiv.org/abs/2510.03580, DOI: https://doi.org/10.1016/j.disc.2026.115222. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03580.MaxLength

/-!
# Shift Embeddings on Wreath Alphabets and Generalized Permutations

Order-preserving shift embeddings $\Psi_k$ (`psiFinset`, `psiFinsetLe`) on subsets of $I_n^m$ and
$\psi_k$ (`EquivariantWreathPerm.psiPerm`, `psiPermLe`) on generalized permutations, cardinality
preservation, injectivity, root-exponent sum shift, and non-homomorphism witness, under standard
Lean axioms.

## Main declarations

- `WreathElem.psiEmbLe`, `WreathElem.psiEmb`, `psiFinsetLe`, `psiFinset`, `psiPreimageLe`,
  `card_psiFinset`, `psiFinset_injective`.
- `EquivariantWreathPerm.psiPermLe`, `EquivariantWreathPerm.psiPerm`,
  `EquivariantWreathPerm.psiPerm_injective`, `EquivariantWreathPerm.epsilonSum_psiPerm`,
  `psiPerm_not_mul_hom`.

## Source correspondence

Corresponds to Section 2.1 of `Arxiv.tex` (`arXiv:2510.03580`,
lines 561–604; `\label{def:psi-map}`, `\label{lem: imageSize}`, `\label{lem:injective}`).
-/

@[expose] public section

namespace Papers.arxiv_2510_03580

open ComplexReflectionGroup

section PsiEmbeddings

namespace WreathElem

/-- Order-preserving shift embedding `WreathElem m n ↪o WreathElem m' n` for `hle : m ≤ m'`,
sending $\xi_m^a(x) \mapsto \zeta_{m'}^{a + (m' - m)}(x)$ (`\label{def:psi-map}`). -/
noncomputable def psiEmbLe {m m' n : ℕ} (hle : m ≤ m') : WreathElem m n ↪o WreathElem m' n where
  toFun z := mk ⟨z.expOf.val + (m' - m), Nat.lt_of_lt_of_eq
    (Nat.add_lt_add_right z.expOf.isLt (m' - m)) (Nat.add_sub_cancel' hle)⟩ z.coordOf
  inj' z₁ z₂ h := by
    have hm : 0 < m := z₁.expOf.pos; have hp := mk_eq_mk_iff.mp h
    have hexp : z₁.expOf = z₂.expOf :=
      Fin.ext (by have hv := congrArg Fin.val hp.1; dsimp only at hv; omega)
    rw [← mk_expOf_coordOf hm z₁, ← mk_expOf_coordOf hm z₂, hexp, hp.2]
  map_rel_iff' {z₁ z₂} := by
    have hm' : 0 < m' := Nat.lt_of_lt_of_le z₁.expOf.pos hle
    change mk ⟨z₁.expOf.val + (m' - m), _⟩ z₁.coordOf ≤
        mk ⟨z₂.expOf.val + (m' - m), _⟩ z₂.coordOf ↔ z₁ ≤ z₂
    rw [mk_le_mk_iff hm', le_iff]; simp only [Fin.lt_def, Fin.ext_iff]; constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, h2⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, h2⟩

theorem psiEmbLe_def {m m' n : ℕ} (hle : m ≤ m') (z : WreathElem m n) :
    psiEmbLe hle z = mk ⟨z.expOf.val + (m' - m), Nat.lt_of_lt_of_eq
      (Nat.add_lt_add_right z.expOf.isLt (m' - m)) (Nat.add_sub_cancel' hle)⟩ z.coordOf := rfl

@[simp, grind =] theorem expOf_psiEmbLe {m m' n : ℕ} (hle : m ≤ m') (z : WreathElem m n) :
    (psiEmbLe hle z).expOf = ⟨z.expOf.val + (m' - m), Nat.lt_of_lt_of_eq
      (Nat.add_lt_add_right z.expOf.isLt (m' - m)) (Nat.add_sub_cancel' hle)⟩ := by
  rw [psiEmbLe_def, expOf_mk (Nat.lt_of_lt_of_le z.expOf.pos hle)]

@[simp, grind =] theorem coordOf_psiEmbLe {m m' n : ℕ} (hle : m ≤ m') (z : WreathElem m n) :
    (psiEmbLe hle z).coordOf = z.coordOf := by
  rw [psiEmbLe_def, coordOf_mk (Nat.lt_of_lt_of_le z.expOf.pos hle)]

/-- Evaluation of `psiEmbLe` on `WreathElem.mk a x`. -/
theorem psiEmbLe_mk {m m' n : ℕ} (hle : m ≤ m') (a : Fin m) (x : Fin n) :
    psiEmbLe hle (mk a x) = mk ⟨a.val + (m' - m), Nat.lt_of_lt_of_eq
      (Nat.add_lt_add_right a.isLt (m' - m)) (Nat.add_sub_cancel' hle)⟩ x := by
  rw [psiEmbLe_def, mk_eq_mk_iff]
  exact ⟨Fin.ext (by dsimp only; rw [expOf_mk a.pos]), coordOf_mk a.pos a x⟩

@[simp] theorem psiEmbLe_refl {m n : ℕ} (z : WreathElem m n) : psiEmbLe (le_refl m) z = z := by
  rw [psiEmbLe_def, show (⟨z.expOf.val + (m - m), Nat.lt_of_lt_of_eq
    (Nat.add_lt_add_right z.expOf.isLt _) (Nat.add_sub_cancel' (le_refl m))⟩ : Fin m) = z.expOf
    from Fin.ext (by dsimp only; omega), mk_expOf_coordOf z.expOf.pos]

/-- Composition law for `psiEmbLe` across `m₁ ≤ m₂ ≤ m₃`. -/
theorem psiEmbLe_trans {m₁ m₂ m₃ n : ℕ} (h₁ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₃) (z : WreathElem m₁ n) :
    psiEmbLe h₂ (psiEmbLe h₁ z) = psiEmbLe (h₁.trans h₂) z := by
  have hm₃ : 0 < m₃ := Nat.lt_of_lt_of_le z.expOf.pos (h₁.trans h₂)
  rw [← mk_expOf_coordOf hm₃ (psiEmbLe h₂ _), ← mk_expOf_coordOf hm₃ (psiEmbLe (h₁.trans h₂) z),
    mk_eq_mk_iff]
  exact ⟨Fin.ext (by simp [expOf_psiEmbLe]; omega), by simp [coordOf_psiEmbLe]⟩

/-- Order-preserving shift embedding `WreathElem m n ↪o WreathElem (m + k) n` sending
$\xi_m^a(x) \mapsto \zeta_{m+k}^{a+k}(x)$ (`\label{def:psi-map}`). -/
noncomputable def psiEmb (m n k : ℕ) : WreathElem m n ↪o WreathElem (m + k) n :=
  psiEmbLe (Nat.le_add_right m k)

theorem psiEmb_def (m n k : ℕ) : psiEmb m n k = psiEmbLe (Nat.le_add_right m k) := rfl

/-- Explicit formula for `psiEmb m n k z`. -/
theorem psiEmb_apply (m n k : ℕ) (z : WreathElem m n) :
    psiEmb m n k z = mk ⟨z.expOf.val + k, by have := z.expOf.isLt; omega⟩ z.coordOf := by
  rw [psiEmb_def, psiEmbLe_def]; congr 1; exact Fin.ext (by dsimp only; omega)

@[simp, grind =] theorem expOf_psiEmb {m n k : ℕ} (z : WreathElem m n) :
    (psiEmb m n k z).expOf = ⟨z.expOf.val + k, by have := z.expOf.isLt; omega⟩ := by
  rw [psiEmb_def, expOf_psiEmbLe]; exact Fin.ext (by dsimp only; omega)

@[simp, grind =] theorem coordOf_psiEmb {m n k : ℕ} (z : WreathElem m n) :
    (psiEmb m n k z).coordOf = z.coordOf := by rw [psiEmb_def, coordOf_psiEmbLe]

@[simp, grind =] theorem psiEmb_mk {m n k : ℕ} (a : Fin m) (x : Fin n) :
    psiEmb m n k (mk a x) = mk ⟨a.val + k, by have := a.isLt; omega⟩ x := by
  rw [psiEmb_apply, mk_eq_mk_iff]
  exact ⟨Fin.ext (by dsimp only; rw [expOf_mk a.pos]), coordOf_mk a.pos a x⟩

@[simp] theorem psiEmb_zero {m n : ℕ} (z : WreathElem m n) : psiEmb m n 0 z = z := psiEmbLe_refl z

/-- Composing `psiEmb m n k₁` and `psiEmb (m + k₁) n k₂` equals `psiEmbLe`. -/
theorem psiEmb_add_eq_psiEmbLe {m n k₁ k₂ : ℕ} (z : WreathElem m n) :
    psiEmb (m + k₁) n k₂ (psiEmb m n k₁ z) = psiEmbLe (by omega : m ≤ m + k₁ + k₂) z :=
  psiEmbLe_trans _ _ z

/-- Additivity of `psiEmb` under shift composition (`m + k₁ + k₂ ≤ m + (k₁ + k₂)`). -/
theorem psiEmb_add {m n k₁ k₂ : ℕ} (z : WreathElem m n) :
    psiEmbLe (Nat.add_assoc m k₁ k₂).le (psiEmb (m + k₁) n k₂ (psiEmb m n k₁ z)) =
      psiEmb m n (k₁ + k₂) z := by rw [psiEmb_add_eq_psiEmbLe, psiEmbLe_trans, psiEmb_def]

end WreathElem

/-- Image of a finset `S : Finset (WreathElem m n)` under `WreathElem.psiEmbLe hle`. -/
noncomputable def psiFinsetLe {m m' n : ℕ} (hle : m ≤ m') (S : Finset (WreathElem m n)) :
    Finset (WreathElem m' n) := S.map (WreathElem.psiEmbLe hle).toEmbedding

theorem psiFinsetLe_def {m m' n : ℕ} (hle : m ≤ m') (S : Finset (WreathElem m n)) :
    psiFinsetLe hle S = S.map (WreathElem.psiEmbLe hle).toEmbedding := rfl

@[simp, grind =] theorem mem_psiFinsetLe_iff {m m' n : ℕ} {hle : m ≤ m'}
    {S : Finset (WreathElem m n)} {y : WreathElem m' n} :
    y ∈ psiFinsetLe hle S ↔ ∃ z ∈ S, WreathElem.psiEmbLe hle z = y := by
  rw [psiFinsetLe_def, Finset.mem_map]; rfl

@[simp, grind =] theorem card_psiFinsetLe {m m' n : ℕ} (hle : m ≤ m')
    (S : Finset (WreathElem m n)) : (psiFinsetLe hle S).card = S.card := Finset.card_map _

/-- Injectivity of `psiFinsetLe hle`. -/
theorem psiFinsetLe_injective {m m' n : ℕ} (hle : m ≤ m') :
    Function.Injective (psiFinsetLe (m := m) (m' := m') (n := n) hle) :=
  fun _ _ h ↦ Finset.map_injective (WreathElem.psiEmbLe hle).toEmbedding h

@[simp] theorem psiFinsetLe_empty {m m' n : ℕ} (hle : m ≤ m') :
    psiFinsetLe hle (∅ : Finset (WreathElem m n)) = ∅ := Finset.map_empty _

@[simp] theorem psiFinsetLe_refl {m n : ℕ} (S : Finset (WreathElem m n)) :
    psiFinsetLe (le_refl m) S = S := by
  ext z; simp only [mem_psiFinsetLe_iff, WreathElem.psiEmbLe_refl, exists_eq_right]

/-- Transitivity of `psiFinsetLe`. -/
theorem psiFinsetLe_trans {m₁ m₂ m₃ n : ℕ} (h₁ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₃)
    (S : Finset (WreathElem m₁ n)) :
    psiFinsetLe h₂ (psiFinsetLe h₁ S) = psiFinsetLe (h₁.trans h₂) S := by
  ext y; simp only [mem_psiFinsetLe_iff]; constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, (WreathElem.psiEmbLe_trans h₁ h₂ z).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨WreathElem.psiEmbLe h₁ z, ⟨z, hz, rfl⟩, WreathElem.psiEmbLe_trans h₁ h₂ z⟩

@[simp, grind =] theorem wNormSet_psiFinsetLe {m m' n : ℕ} (hle : m ≤ m')
    (S : Finset (WreathElem m n)) : wNormSet (psiFinsetLe hle S) = wNormSet S := by
  ext x; simp only [mem_wNormSet_iff, mem_psiFinsetLe_iff]; constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, (WreathElem.coordOf_psiEmbLe hle z).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨WreathElem.psiEmbLe hle z, ⟨z, hz, rfl⟩, WreathElem.coordOf_psiEmbLe hle z⟩

/-- Order-embedding compatibility: `orderEmbOfFin` commutes with `psiFinsetLe`. -/
theorem orderEmbOfFin_psiFinsetLe {m m' n : ℕ} (hle : m ≤ m') (P : Finset (WreathElem m n))
    (i : Fin P.card) :
    (psiFinsetLe hle P).orderEmbOfFin (card_psiFinsetLe hle P) i =
      WreathElem.psiEmbLe hle (P.orderEmbOfFin rfl i) :=
  DFunLike.congr_fun (Finset.orderEmbOfFin_unique' (s := psiFinsetLe hle P)
    (f := (P.orderEmbOfFin rfl).trans (WreathElem.psiEmbLe hle)) (card_psiFinsetLe hle P) fun j ↦
      mem_psiFinsetLe_iff.mpr ⟨P.orderEmbOfFin rfl j, Finset.orderEmbOfFin_mem P rfl j, rfl⟩).symm i

/-- The power-set shift map $\Psi_k : \mathcal{P}(I_n^m) \to \mathcal{P}(I_n^{m+k})$
(`\label{def:psi-map}`). -/
noncomputable def psiFinset (m n k : ℕ) (S : Finset (WreathElem m n)) :
    Finset (WreathElem (m + k) n) := S.map (WreathElem.psiEmb m n k).toEmbedding

theorem psiFinset_def (m n k : ℕ) (S : Finset (WreathElem m n)) :
    psiFinset m n k S = S.map (WreathElem.psiEmb m n k).toEmbedding := rfl

theorem psiFinset_eq_psiFinsetLe (m n k : ℕ) (S : Finset (WreathElem m n)) :
    psiFinset m n k S = psiFinsetLe (Nat.le_add_right m k) S := rfl

@[simp, grind =] theorem mem_psiFinset_iff {m n k : ℕ} {S : Finset (WreathElem m n)}
    {y : WreathElem (m + k) n} :
    y ∈ psiFinset m n k S ↔ ∃ z ∈ S, WreathElem.psiEmb m n k z = y := mem_psiFinsetLe_iff

/-- $\Psi_k$ preserves cardinality (`\label{lem: imageSize}`). -/
@[simp, grind =] theorem card_psiFinset (m n k : ℕ) (S : Finset (WreathElem m n)) :
    (psiFinset m n k S).card = S.card := card_psiFinsetLe _ S

/-- $\Psi_k$ is injective on subsets of $I_n^m$ (`\label{lem:injective}`). -/
theorem psiFinset_injective (m n k : ℕ) : Function.Injective (psiFinset m n k) :=
  fun _ _ h ↦ psiFinsetLe_injective (Nat.le_add_right m k) h

@[simp] theorem psiFinset_empty (m n k : ℕ) :
    psiFinset m n k (∅ : Finset (WreathElem m n)) = ∅ := psiFinsetLe_empty _

@[simp] theorem psiFinset_zero (m n : ℕ) (S : Finset (WreathElem m n)) :
    psiFinset m n 0 S = S := psiFinsetLe_refl S

/-- Composing `psiFinset m n k₁` and `psiFinset (m + k₁) n k₂` equals `psiFinsetLe`. -/
theorem psiFinset_add_eq_psiFinsetLe (m n k₁ k₂ : ℕ) (S : Finset (WreathElem m n)) :
    psiFinset (m + k₁) n k₂ (psiFinset m n k₁ S) =
      psiFinsetLe (by omega : m ≤ m + k₁ + k₂) S := psiFinsetLe_trans _ _ S

/-- Additivity of `psiFinset` under composition (`m + k₁ + k₂ ≤ m + (k₁ + k₂)`). -/
theorem psiFinset_add (m n k₁ k₂ : ℕ) (S : Finset (WreathElem m n)) :
    psiFinsetLe (Nat.add_assoc m k₁ k₂).le (psiFinset (m + k₁) n k₂ (psiFinset m n k₁ S)) =
      psiFinset m n (k₁ + k₂) S := by
  rw [psiFinset_add_eq_psiFinsetLe, psiFinsetLe_trans, psiFinset_eq_psiFinsetLe]

@[simp, grind =] theorem wNormSet_psiFinset (m n k : ℕ) (S : Finset (WreathElem m n)) :
    wNormSet (psiFinset m n k S) = wNormSet S := wNormSet_psiFinsetLe _ S

/-- Preimage of `Q : Finset (WreathElem m' n)` under `WreathElem.psiEmbLe hle`. -/
noncomputable def psiPreimageLe {m m' n : ℕ} (hle : m ≤ m') (Q : Finset (WreathElem m' n)) :
    Finset (WreathElem m n) := Finset.univ.filter fun y ↦ WreathElem.psiEmbLe hle y ∈ Q

theorem psiPreimageLe_def {m m' n : ℕ} (hle : m ≤ m') (Q : Finset (WreathElem m' n)) :
    psiPreimageLe hle Q = Finset.univ.filter fun y ↦ WreathElem.psiEmbLe hle y ∈ Q := rfl

@[simp, grind =] theorem mem_psiPreimageLe_iff {m m' n : ℕ} {hle : m ≤ m'}
    {Q : Finset (WreathElem m' n)} {y : WreathElem m n} :
    y ∈ psiPreimageLe hle Q ↔ WreathElem.psiEmbLe hle y ∈ Q := by simp [psiPreimageLe_def]

@[simp] theorem psiPreimageLe_psiFinsetLe {m m' n : ℕ} (hle : m ≤ m')
    (S : Finset (WreathElem m n)) : psiPreimageLe hle (psiFinsetLe hle S) = S := by
  ext y; rw [mem_psiPreimageLe_iff, mem_psiFinsetLe_iff]
  exact ⟨fun ⟨z, hz, heq⟩ ↦ (WreathElem.psiEmbLe hle).injective heq ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩

/-- When every element of `Q` has exponent at least `m' - m`, `psiPreimageLe hle Q` is a true
right inverse of `psiFinsetLe hle`. -/
theorem psiFinsetLe_psiPreimageLe_eq {m m' n : ℕ} (hle : m ≤ m')
    {Q : Finset (WreathElem m' n)} (hQ : ∀ z ∈ Q, m' - m ≤ z.expOf.val) :
    psiFinsetLe hle (psiPreimageLe hle Q) = Q := by
  ext z; rw [mem_psiFinsetLe_iff]; constructor
  · rintro ⟨y, hy, rfl⟩; exact mem_psiPreimageLe_iff.mp hy
  · intro hz; have hge := hQ z hz; have hlt := z.expOf.isLt
    let y : WreathElem m n := WreathElem.mk ⟨z.expOf.val - (m' - m), by omega⟩ z.coordOf
    have hy_emb : WreathElem.psiEmbLe hle y = z := by
      rw [WreathElem.psiEmbLe_mk]
      calc WreathElem.mk ⟨z.expOf.val - (m' - m) + (m' - m), _⟩ z.coordOf
          = WreathElem.mk z.expOf z.coordOf := by congr 1; exact Fin.ext (by dsimp only; omega)
        _ = z := WreathElem.mk_expOf_coordOf z.expOf.pos z
    exact ⟨y, mem_psiPreimageLe_iff.mpr (hy_emb ▸ hz), hy_emb⟩

namespace EquivariantWreathPerm

/-- Shift map $\mathrm{EquivariantWreathPerm}(m, n) \to \mathrm{EquivariantWreathPerm}(m', n)$
for `hm : 0 < m` and `hle : m ≤ m'`, mapping $w(j) \mapsto \Psi_{m'-m}(w(j))$ on `[n]`. -/
noncomputable def psiPermLe {m m' n : ℕ} (hm : 0 < m) (hle : m ≤ m')
    (w : EquivariantWreathPerm m n) : EquivariantWreathPerm m' n :=
  EquivariantWreathPerm.ofBaseFn (Nat.lt_of_lt_of_le hm hle)
    (fun j ↦ WreathElem.psiEmbLe hle (w.1 (WreathElem.baseElem hm j)))
    fun _ _ h ↦ injective_coordOf_apply_baseElem hm w <| by
      simpa only [WreathElem.coordOf_psiEmbLe] using h

theorem psiPermLe_def {m m' n : ℕ} (hm : 0 < m) (hle : m ≤ m') (w : EquivariantWreathPerm m n) :
    psiPermLe hm hle w = EquivariantWreathPerm.ofBaseFn (Nat.lt_of_lt_of_le hm hle)
      (fun j ↦ WreathElem.psiEmbLe hle (w.1 (WreathElem.baseElem hm j)))
      (fun _ _ h ↦ injective_coordOf_apply_baseElem hm w <| by
        simpa only [WreathElem.coordOf_psiEmbLe] using h) := rfl

@[simp, grind =] theorem psiPermLe_apply_baseElem {m m' n : ℕ} (hm : 0 < m) (hle : m ≤ m')
    (hm' : 0 < m') (w : EquivariantWreathPerm m n) (j : Fin n) :
    (psiPermLe hm hle w).1 (WreathElem.baseElem hm' j) =
      WreathElem.psiEmbLe hle (w.1 (WreathElem.baseElem hm j)) := by
  dsimp only [psiPermLe]; exact ofBaseFn_apply_baseElem hm' _ _ j

@[simp, grind =] theorem psiPermLe_apply_mk {m m' n : ℕ} (hm : 0 < m) (hle : m ≤ m')
    (w : EquivariantWreathPerm m n) (a : Fin m') (j : Fin n) :
    (psiPermLe hm hle w).1 (WreathElem.mk a j) =
      WreathElem.mk (a + (WreathElem.psiEmbLe hle (w.1 (WreathElem.baseElem hm j))).expOf)
        (w.1 (WreathElem.baseElem hm j)).coordOf := by
  have hm' := Nat.lt_of_lt_of_le hm hle
  have hinj : Function.Injective fun k : Fin n ↦
      (WreathElem.psiEmbLe hle (w.1 (WreathElem.baseElem hm k))).coordOf :=
    fun _ _ h ↦ injective_coordOf_apply_baseElem hm w <| by
      simpa only [WreathElem.coordOf_psiEmbLe] using h
  change (EquivariantWreathPerm.ofBaseFn hm' _ hinj).1 (WreathElem.mk a j) = _
  rw [ofBaseFn_apply_mk hm', WreathElem.coordOf_psiEmbLe]

/-- Injectivity of `psiPermLe`. -/
theorem psiPermLe_injective {m m' n : ℕ} (hm : 0 < m) (hle : m ≤ m') :
    Function.Injective (psiPermLe (n := n) hm hle) := fun w₁ w₂ h ↦
  wreathPerm_eq_of_eqOn_base hm fun j ↦ (WreathElem.psiEmbLe hle).injective <| by
    have hm' := Nat.lt_of_lt_of_le hm hle
    rw [← psiPermLe_apply_baseElem hm hle hm' w₁ j, ← psiPermLe_apply_baseElem hm hle hm' w₂ j, h]

/-- Root-exponent sum of `psiPermLe hm hle w`: increases by `n * (m' - m)`. -/
theorem epsilonSum_psiPermLe {m m' n : ℕ} (hm : 0 < m) (hle : m ≤ m')
    (w : EquivariantWreathPerm m n) :
    epsilonSum (Nat.lt_of_lt_of_le hm hle) (psiPermLe hm hle w) =
      epsilonSum hm w + n * (m' - m) := by
  have hm' := Nat.lt_of_lt_of_le hm hle; rw [epsilonSum_def, epsilonSum_def]
  simp only [psiPermLe_apply_baseElem hm hle hm', WreathElem.expOf_psiEmbLe,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The permutation shift map $\psi_k : \Z_m \wr S_n \to \Z_{m+k} \wr S_n$
(`\label{def:psi-map}`). -/
noncomputable def psiPerm {m n : ℕ} (hm : 0 < m) (k : ℕ) (w : EquivariantWreathPerm m n) :
    EquivariantWreathPerm (m + k) n := psiPermLe hm (Nat.le_add_right m k) w

theorem psiPerm_def {m n : ℕ} (hm : 0 < m) (k : ℕ) (w : EquivariantWreathPerm m n) :
    psiPerm hm k w = psiPermLe hm (Nat.le_add_right m k) w := rfl

@[simp, grind =] theorem psiPerm_apply_baseElem {m n : ℕ} (hm : 0 < m) (k : ℕ)
    (hmk : 0 < m + k) (w : EquivariantWreathPerm m n) (j : Fin n) :
    (psiPerm hm k w).1 (WreathElem.baseElem hmk j) =
      WreathElem.psiEmb m n k (w.1 (WreathElem.baseElem hm j)) := by
  rw [psiPerm_def, psiPermLe_apply_baseElem hm _ hmk]; rfl

@[simp, grind =] theorem psiPerm_apply_mk {m n : ℕ} (hm : 0 < m) (k : ℕ)
    (w : EquivariantWreathPerm m n) (a : Fin (m + k)) (j : Fin n) :
    (psiPerm hm k w).1 (WreathElem.mk a j) =
      WreathElem.mk (a + (WreathElem.psiEmb m n k (w.1 (WreathElem.baseElem hm j))).expOf)
        (w.1 (WreathElem.baseElem hm j)).coordOf := by rw [psiPerm_def, psiPermLe_apply_mk]; rfl

/-- Injectivity of $\psi_k : \Z_m \wr S_n \to \Z_{m+k} \wr S_n$ (`\label{lem:injective}`). -/
theorem psiPerm_injective {m n : ℕ} (hm : 0 < m) (k : ℕ) :
    Function.Injective (psiPerm (n := n) hm k) := psiPermLe_injective hm (Nat.le_add_right m k)

/-- Root-exponent sum of `psiPerm hm k w`: increases by `n * k`. -/
theorem epsilonSum_psiPerm {m n : ℕ} (hm : 0 < m) (k : ℕ) (w : EquivariantWreathPerm m n) :
    epsilonSum (Nat.add_pos_left hm k) (psiPerm hm k w) = epsilonSum hm w + n * k := by
  simpa [psiPerm_def] using epsilonSum_psiPermLe hm (Nat.le_add_right m k) w

@[simp] theorem psiPerm_zero {m n : ℕ} (hm : 0 < m) (w : EquivariantWreathPerm m n) :
    psiPerm hm 0 w = w :=
  wreathPerm_eq_of_eqOn_base hm fun j ↦ by
    rw [psiPerm_apply_baseElem hm 0 hm w j, WreathElem.psiEmb_zero]

/-- Action of `psiPerm hm k (w * σ)` on base elements: adds `k` after `Fin m` addition. -/
theorem psiPerm_mul_apply_baseElem {m n : ℕ} (hm : 0 < m) (k : ℕ)
    (w σ : EquivariantWreathPerm m n) (j : Fin n) :
    (psiPerm hm k (w * σ)).1 (WreathElem.baseElem (Nat.add_pos_left hm k) j) =
      let zσ := σ.1 (WreathElem.baseElem hm j)
      let zw := w.1 (WreathElem.baseElem hm zσ.coordOf)
      WreathElem.mk ⟨(zσ.expOf + zw.expOf).val + k, by have := (zσ.expOf + zw.expOf).isLt; omega⟩
        zw.coordOf := by
  have hnz : NeZero m := ⟨hm.ne'⟩
  rw [psiPerm_apply_baseElem, Subgroup.coe_mul, Equiv.Perm.mul_apply]
  let zσ := σ.1 (WreathElem.baseElem hm j); let zw := w.1 (WreathElem.baseElem hm zσ.coordOf)
  have hzσ : zσ = (WreathElem.primRootOfUnity m ^ zσ.expOf.val) •
      WreathElem.baseElem hm zσ.coordOf := by
    rw [WreathElem.baseElem_def, WreathElem.smul_mk, WreathElem.rootExp_mk_pow,
      show zσ.expOf + ⟨0, hm⟩ = zσ.expOf by ext; simp]
    exact (WreathElem.mk_expOf_coordOf hm zσ).symm
  have hws : w.1 zσ = WreathElem.mk (zσ.expOf + zw.expOf) zw.coordOf :=
    calc w.1 zσ = w.1 ((WreathElem.primRootOfUnity m ^ zσ.expOf.val) •
          WreathElem.baseElem hm zσ.coordOf) := congrArg w.1 hzσ
      _ = (WreathElem.primRootOfUnity m ^ zσ.expOf.val) • zw := equivariant_smul_eq w _ _
      _ = (WreathElem.primRootOfUnity m ^ zσ.expOf.val) •
          WreathElem.mk zw.expOf zw.coordOf := by rw [WreathElem.mk_expOf_coordOf hm zw]
      _ = WreathElem.mk (zσ.expOf + zw.expOf) zw.coordOf := by
          rw [WreathElem.smul_mk, WreathElem.rootExp_mk_pow]
  change WreathElem.psiEmb m n k (w.1 zσ) = _; rw [hws, WreathElem.psiEmb_mk]

/-- Action of `psiPerm hm k w * psiPerm hm k σ` on base elements: adds `k` before `Fin (m + k)`
addition. -/
theorem mul_psiPerm_apply_baseElem {m n : ℕ} (hm : 0 < m) (k : ℕ)
    (w σ : EquivariantWreathPerm m n) (j : Fin n) :
    (psiPerm hm k w * psiPerm hm k σ).1 (WreathElem.baseElem (Nat.add_pos_left hm k) j) =
      let zσ := σ.1 (WreathElem.baseElem hm j)
      let zw := w.1 (WreathElem.baseElem hm zσ.coordOf)
      WreathElem.mk ((⟨zσ.expOf.val + k, by have := zσ.expOf.isLt; omega⟩ : Fin (m + k)) +
        ⟨zw.expOf.val + k, by have := zw.expOf.isLt; omega⟩) zw.coordOf := by
  rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, psiPerm_apply_baseElem, WreathElem.psiEmb_apply,
    psiPerm_apply_mk, WreathElem.expOf_psiEmb]

/-- Remark (`Arxiv.tex` lines 581–584): `psiPerm hm k` fails to preserve `1 * 1` whenever
`0 < m`, `0 < n`, and `0 < k`. -/
theorem psiPerm_one_mul_ne {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    psiPerm (n := n) hm k (1 * 1) ≠ psiPerm hm k 1 * psiPerm hm k 1 := by
  intro h
  have hj := congrArg (fun w : EquivariantWreathPerm (m + k) n ↦
    (w.1 (WreathElem.baseElem (Nat.add_pos_left hm k) ⟨0, hn⟩)).expOf.val) h
  rw [psiPerm_mul_apply_baseElem, mul_psiPerm_apply_baseElem] at hj
  simp only [OneMemClass.coe_one, Equiv.Perm.one_apply, WreathElem.coordOf_baseElem,
    WreathElem.expOf_baseElem, zero_add, WreathElem.expOf_mk (Nat.add_pos_left hm k),
    Fin.val_add, add_zero, Nat.zero_mod] at hj
  by_cases h2 : k + k < m + k
  · rw [Nat.mod_eq_of_lt h2] at hj; omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h2), Nat.mod_eq_of_lt (by omega)] at hj; omega

/-- Remark (`Arxiv.tex` lines 581–584): for `0 < m`, `0 < n`, and `0 < k`, `psiPerm hm k` is not a
group homomorphism. -/
theorem psiPerm_not_mul_hom {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    ¬ ∀ w₁ w₂ : EquivariantWreathPerm m n,
      psiPerm (n := n) hm k (w₁ * w₂) = psiPerm hm k w₁ * psiPerm hm k w₂ :=
  fun h ↦ psiPerm_one_mul_ne hm hn hk (h 1 1)

end EquivariantWreathPerm

end PsiEmbeddings

end Papers.arxiv_2510_03580
