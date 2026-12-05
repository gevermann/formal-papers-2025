module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Bishop, Eduard Schesler, "A branch
   group with unsolvable conjugacy problem", arXiv:2509.12161, https://arxiv.org/abs/2509.12161v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12161.BranchStructure
public import Papers.arxiv_2509_12161.Conjugacy
public import Papers.arxiv_2509_12161.ComputableChain

/-!
# Effective Residual Finiteness and Recursive Presentability of $\Gamma_0$ (`arXiv:2509.12161v2`)

Formalizes Section 6 ("Preservation of effective residual finiteness") of Alex Bishop and
Eduard Schesler, *A branch group with unsolvable conjugacy problem* (`arXiv:2509.12161v2`):

1. **Finite generating system for $\Gamma_0$**: `mGamma`, `gammaGenEquiv`, `gammaGenHom`, and
   `gammaGenHom_surjective`.
2. **Stabilizer quotient criterion**:
   iterated section contraction along `length_contraction` and the $G$-word-length sum invariant
   (`gWordLen`) establishing `effectiveness_via_stabilizer_quotients` and
   `gammaGenHom_eq_one_iff_levelHom_eq_one`.
3. **Mixed-radix level-$m$ encoding and computable tree action**: `Primrec₂` codecs
   `decodeMixedRadix` and `encodeMixedRadix`, `levelWordEquivFin`, and computable level-$m$
   permutation tables matching `bAut N 0` and `tildeAut N 0` via `tildeAut_smul_zero` and
   `tildeAut_smul_succ`.
4. **Effective residual finiteness and recursive presentability**: `isEFRFPlus_Gamma_zero`,
   `isRecursivelyPresented_Gamma_zero`, and the packaged existence theorem
   `exists_computable_branch_isEFRFPlus_isRecursivelyPresented`, proved under standard Lean axioms.

## Source correspondence

- `arxiv_v2.tex` (`arXiv:2509.12161v2`), Section 6:
  - Lemma `\label{lem:effectiveness-via-stabilizer-quotients}`:
    `effectiveness_via_stabilizer_quotients`, `gammaGenHom_eq_one_iff_levelHom_eq_one`.
  - Proposition `\label{prop:Gamma-eff-res-fin}`:
    `isEFRFPlus_Gamma_zero`, `isRecursivelyPresented_Gamma_zero`,
    `exists_computable_branch_isEFRFPlus_isRecursivelyPresented`.

## Formalization Notes

- `arxiv_v2.tex` (`arXiv:2509.12161v2`), proof of
  `\label{lem:effectiveness-via-stabilizer-quotients}` (lines 997--1021): the lemma statement
  itself is sound and proved unconditionally above, but the paper's proof claims that contracting
  $\ell$ times to $|u| = \ell$ gives $\widetilde{(g,\sigma)}^{[\ell]} \in
  \mathrm{St}_{\Gamma_\ell}(\ell)$ and hence $\varphi_k(g) = \mathrm{id}$, $\psi_k(\sigma) =
  \mathrm{id}$ for all $\ell < k \le 2\ell$; this fails at $k = \ell + 1$ because
  $\widetilde{h}^{[\ell]}$ always acts trivially on level 1 of $\mathcal{T}_X^{[\ell]}$. Contracting
  $\ell - 1$ times to `levelStabilizer ⊤ 2` on `Gamma N m` repairs the argument cleanly
  (counterexample witness committed in `Main.lean`).
-/

namespace Papers.arxiv_2509_12161

public section

open PaperLib
open scoped SeqTreeWord

/-! ### 1. Finite Generating System $\Sigma_0$ for $\Gamma_0$ -/

/-- Number of canonical finite generators of `Gamma N 0`: `n₀` generators of `G`, all elements of
`AltLetter6`, and all elements of `alternatingGroup (Alphabet N 0)`. -/
noncomputable abbrev mGamma (G : Type*) [Group G] (N : ResidualChain G) (n₀ : ℕ) : ℕ :=
  n₀ + Fintype.card AltLetter6 + Fintype.card (alternatingGroup (Alphabet N 0))

/-- Canonical finitization equivalence for `alternatingGroup (Alphabet N 0)`. -/
noncomputable def altAlpha0EquivFin {G : Type*} [Group G] (N : ResidualChain G) :
    alternatingGroup (Alphabet N 0) ≃ Fin (Fintype.card (alternatingGroup (Alphabet N 0))) := by
  classical exact Fintype.equivFin _

/-- Equivalence partitioning `Fin (mGamma G N n₀)` into generators from `Fin n₀`, `AltLetter6`,
and `alternatingGroup (Alphabet N 0)`. -/
noncomputable def gammaGenEquiv {G : Type*} [Group G] (N : ResidualChain G) (n₀ : ℕ) :
    (Fin n₀ ⊕ AltLetter6) ⊕ alternatingGroup (Alphabet N 0) ≃ Fin (mGamma G N n₀) :=
  (Equiv.sumCongr
    ((Equiv.sumCongr (Equiv.refl (Fin n₀)) altLetter6EquivFin).trans finSumFinEquiv)
    (altAlpha0EquivFin N)).trans finSumFinEquiv

/-- Generator assignment `Fin (mGamma G N n₀) → Gamma N 0` corresponding to `φG`, `AltLetter6`,
and `BSubgroup N 0`. -/
noncomputable def gammaGenVal {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (N : ResidualChain G) :
    Fin (mGamma G N n₀) → Gamma N 0 := fun idx ↦
  match (gammaGenEquiv N n₀).symm idx with
  | Sum.inl (Sum.inl i) => gammaEmbed N 0 (φG (FreeGroup.of i))
  | Sum.inl (Sum.inr σ) => ⟨tildeAut N 0 (1, σ), tildeAut_mem_Gamma N 0 (1, σ)⟩
  | Sum.inr τ => ⟨bAut N 0 τ, bAut_mem_Gamma N 0 τ⟩

/-- Canonical homomorphism `FreeGroup (Fin (mGamma G N n₀)) →* Gamma N 0`. -/
noncomputable def gammaGenHom {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (N : ResidualChain G) :
    FreeGroup (Fin (mGamma G N n₀)) →* Gamma N 0 :=
  FreeGroup.lift (gammaGenVal φG N)

theorem gammaGenHom_def {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (N : ResidualChain G) :
    gammaGenHom φG N = FreeGroup.lift (gammaGenVal φG N) := by
  rfl

@[simp]
theorem gammaGenHom_of_left {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (N : ResidualChain G) (i : Fin n₀) :
    gammaGenHom φG N (FreeGroup.of (gammaGenEquiv N n₀ (Sum.inl (Sum.inl i)))) =
      gammaEmbed N 0 (φG (FreeGroup.of i)) := by
  simp [gammaGenHom, gammaGenVal]

@[simp]
theorem gammaGenHom_of_mid {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (N : ResidualChain G) (σ : AltLetter6) :
    gammaGenHom φG N (FreeGroup.of (gammaGenEquiv N n₀ (Sum.inl (Sum.inr σ)))) =
      ⟨tildeAut N 0 (1, σ), tildeAut_mem_Gamma N 0 (1, σ)⟩ := by
  simp [gammaGenHom, gammaGenVal]

@[simp]
theorem gammaGenHom_of_right {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (N : ResidualChain G)
    (τ : alternatingGroup (Alphabet N 0)) :
    gammaGenHom φG N (FreeGroup.of (gammaGenEquiv N n₀ (Sum.inr τ))) =
      ⟨bAut N 0 τ, bAut_mem_Gamma N 0 τ⟩ := by
  simp [gammaGenHom, gammaGenVal]

/-- When `φG : FreeGroup (Fin n₀) →* G` is surjective, `gammaGenHom φG N` is surjective onto
`Gamma N 0`. -/
theorem gammaGenHom_surjective {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (hφG : Function.Surjective φG) (N : ResidualChain G) :
    Function.Surjective (gammaGenHom φG N) := by
  have hin_tilde : ∀ h : HGroup G,
      (⟨tildeAut N 0 h, tildeAut_mem_Gamma N 0 h⟩ : Gamma N 0) ∈ (gammaGenHom φG N).range := by
    intro ⟨g, σ⟩
    obtain ⟨u, rfl⟩ := hφG g
    let emb : FreeGroup (Fin n₀) →* FreeGroup (Fin (mGamma G N n₀)) :=
      FreeGroup.map fun i ↦ gammaGenEquiv N n₀ (Sum.inl (Sum.inl i))
    have hemb : ∀ x : FreeGroup (Fin n₀),
        gammaGenHom φG N (emb x) = gammaEmbed N 0 (φG x) := by
      intro x
      induction x using FreeGroup.induction_on with
      | one => simp
      | of i => simp [emb]
      | inv_of i => simp [emb]
      | mul a b ha hb => simp [map_mul, ha, hb]
    refine ⟨emb u * FreeGroup.of (gammaGenEquiv N n₀ (Sum.inl (Sum.inr σ))), ?_⟩
    rw [map_mul, hemb u, gammaGenHom_of_mid]
    refine Subtype.ext ?_
    rw [Subgroup.coe_mul, coe_gammaEmbed, ← map_mul]
    simp
  have hmem : ∀ γ ∈ Gamma N 0,
      ∃ w : FreeGroup (Fin (mGamma G N n₀)), (gammaGenHom φG N w : SeqTreeAut _) = γ := by
    intro γ hγ
    rw [Gamma_eq_closure] at hγ
    induction hγ using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨h, rfl⟩ | hτ
      · obtain ⟨w, hw⟩ := hin_tilde h
        exact ⟨w, congrArg Subtype.val hw⟩
      · obtain ⟨τ, rfl⟩ := (mem_BSubgroup_iff N 0).mp hτ
        exact ⟨FreeGroup.of (gammaGenEquiv N n₀ (Sum.inr τ)),
          congrArg Subtype.val (gammaGenHom_of_right φG N τ)⟩
    | one => exact ⟨1, by simp⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨wx, hwx⟩ := ihx
      obtain ⟨wy, hwy⟩ := ihy
      exact ⟨wx * wy, by simp [map_mul, hwx, hwy]⟩
    | inv x _ ih =>
      obtain ⟨wx, hwx⟩ := ih
      exact ⟨wx⁻¹, by simp [map_inv, hwx]⟩
  intro ⟨γ, hγ⟩
  obtain ⟨w, hw⟩ := hmem γ hγ
  exact ⟨w, Subtype.ext hw⟩

/-! ### 2. Stabilizer Quotient Criterion -/

/-- Minimum `FreeGroup (Fin n₀)` word length representing `g : G` via `φG`. -/
noncomputable def gWordLen {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (g : G) : ℕ :=
  sInf {k : ℕ | ∃ u : FreeGroup (Fin n₀), φG u = g ∧ u.toWord.length = k}

theorem gWordLen_def {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (g : G) :
    gWordLen φG g = sInf {k : ℕ | ∃ u : FreeGroup (Fin n₀), φG u = g ∧ u.toWord.length = k} := by
  rfl

private lemma length_reduce_le {α : Type*} [DecidableEq α] :
    ∀ (L : List (α × Bool)), (FreeGroup.reduce L).length ≤ L.length
  | [] => by simp
  | [x] => by simp
  | a :: b :: L => by
    have ih := length_reduce_le (b :: L)
    rw [FreeGroup.reduce.cons]
    cases hred : FreeGroup.reduce (b :: L) with
    | nil => simp
    | cons c tl =>
      rw [hred] at ih; dsimp only
      split_ifs <;> simp only [List.length_cons] at ih ⊢ <;> omega

private lemma exists_word_of_gWordLen {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) {g : G} (hg : g ∈ φG.range) :
    ∃ u : FreeGroup (Fin n₀), φG u = g ∧ u.toWord.length = gWordLen φG g := by
  obtain ⟨u₀, hu₀⟩ := hg
  have hs : gWordLen φG g ∈ {k : ℕ | ∃ u : FreeGroup (Fin n₀), φG u = g ∧ u.toWord.length = k} :=
    Nat.sInf_mem ⟨u₀.toWord.length, u₀, hu₀, rfl⟩
  exact hs

private lemma gWordLen_le_of_eq {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) {u : FreeGroup (Fin n₀)} {g : G} (hu : φG u = g) :
    gWordLen φG g ≤ u.toWord.length := by
  rw [gWordLen_def]
  exact Nat.sInf_le ⟨u, hu, rfl⟩

private lemma gWordLen_one {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) : gWordLen φG 1 = 0 :=
  Nat.eq_zero_of_le_zero <|
    (gWordLen_le_of_eq φG (u := 1) (map_one φG)).trans_eq (by simp)

private lemma gWordLen_mul_le_of_mem {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) {g₁ g₂ : G} (h₁ : g₁ ∈ φG.range) (h₂ : g₂ ∈ φG.range) :
    gWordLen φG (g₁ * g₂) ≤ gWordLen φG g₁ + gWordLen φG g₂ := by
  obtain ⟨u₁, hu₁, hl₁⟩ := exists_word_of_gWordLen φG h₁
  obtain ⟨u₂, hu₂, hl₂⟩ := exists_word_of_gWordLen φG h₂
  refine (gWordLen_le_of_eq φG (u := u₁ * u₂) (by rw [map_mul, hu₁, hu₂])).trans ?_
  rw [FreeGroup.toWord_mul]
  exact (length_reduce_le _).trans_eq (by simp [hl₁, hl₂])

private lemma gWordLen_list_prod_le {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (l : List G) (hl : ∀ g ∈ l, g ∈ φG.range) :
    gWordLen φG l.prod ≤ (l.map (gWordLen φG)).sum := by
  induction l with
  | nil => simp [gWordLen_one]
  | cons g gs ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    have hg : g ∈ φG.range := hl g List.mem_cons_self
    have hgs : ∀ x ∈ gs, x ∈ φG.range := fun x hx ↦ hl x (List.mem_cons_of_mem g hx)
    have hprod : gs.prod ∈ φG.range := φG.range.list_prod_mem hgs
    exact (gWordLen_mul_le_of_mem φG hg hprod).trans (Nat.add_le_add_left (ih hgs) _)

private lemma sum_map_le_of_sublist {α : Type*} {l₁ l₂ : List α}
    (hsub : List.Sublist l₁ l₂) (f : α → ℕ) :
    (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction hsub with
  | slnil => simp
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega

private lemma prod_fst_eq_map_fst {G : Type*} [Group G] (ws : List (HGroup G)) :
    ws.prod.1 = (ws.map Prod.fst).prod := by
  induction ws with | nil => simp | cons x xs ih => simp [ih]

private lemma sum_gWordLen_blocks_le {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) {B : Type*}
    (blocks : List (List (HGroup G) × B))
    (hmem : ∀ x ∈ blocks.flatMap Prod.fst, x.1 ∈ φG.range) :
    ((blocks.map fun p ↦ (p.1.prod, p.2)).map fun p ↦ gWordLen φG p.1.1).sum ≤
      ((blocks.flatMap Prod.fst).map fun x ↦ gWordLen φG x.1).sum := by
  induction blocks with
  | nil => simp
  | cons blk rest ih =>
    rcases blk with ⟨ws, b⟩
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
    have hws_mem : ∀ g ∈ ws.map Prod.fst, g ∈ φG.range := fun g hg ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
      exact hmem x (List.mem_flatMap.mpr ⟨(ws, b), List.mem_cons_self, hx⟩)
    have hrest_mem : ∀ x ∈ rest.flatMap Prod.fst, x.1 ∈ φG.range := fun x hx ↦
      hmem x (List.mem_flatMap.mpr (by
        obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp hx
        exact ⟨q, List.mem_cons_of_mem _ hq, hxq⟩))
    have hhead : gWordLen φG ws.prod.1 ≤ (ws.map fun x ↦ gWordLen φG x.1).sum := by
      rw [prod_fst_eq_map_fst]
      simpa [List.map_map, Function.comp_def] using
        gWordLen_list_prod_le φG (ws.map Prod.fst) hws_mem
    exact Nat.add_le_add hhead (ih hrest_mem)

private lemma evalAltRight_mul_inr {G H : Type*} [Group G] [Group H]
    (b₁ b₂ : H) (pairs : List (G × H)) :
    Monoid.Coprod.inr b₁ * Monoid.Coprod.evalAltRight b₂ pairs =
      Monoid.Coprod.evalAltRight (b₁ * b₂) pairs := by
  simp only [Monoid.Coprod.evalAltRight_def, map_mul, mul_assoc]

private lemma evalAltRight_inl_mul {G H : Type*} [Group G] [Group H]
    (g : G) (b : H) (pairs : List (G × H)) :
    Monoid.Coprod.inl g * Monoid.Coprod.evalAltRight b pairs =
      Monoid.Coprod.evalAltRight 1 ((g, b) :: pairs) := by
  simp only [Monoid.Coprod.evalAltRight_cons, map_one, one_mul]

private lemma evalAltRight_gammaGenHom_of_list {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (N : ResidualChain G) :
    ∀ L : List (Fin (mGamma G N n₀) × Bool),
      ∃ (bFirst : BSubgroup N 0) (pairs : List (HGroup G × BSubgroup N 0)),
        gammaGenHom φG N (FreeGroup.mk L) =
          prHom N 0 (Monoid.Coprod.evalAltRight bFirst pairs) ∧
        pairs.length ≤ L.length ∧
        (∀ p ∈ pairs, p.1.1 ∈ φG.range) ∧
        (pairs.map fun p ↦ gWordLen φG p.1.1).sum ≤ L.length
  | [] => ⟨1, [], by
      rw [← FreeGroup.one_eq_mk, map_one, Monoid.Coprod.evalAltRight_nil, map_one]
      rw [map_one],
      by simp, by simp, by simp⟩
  | (idx, sign) :: rest => by
    obtain ⟨bRest, pairsRest, hpr, hlen, hrange, hwt⟩ :=
      evalAltRight_gammaGenHom_of_list φG N rest
    have hmk : FreeGroup.mk ((idx, sign) :: rest) =
        (if sign then FreeGroup.of idx else (FreeGroup.of idx)⁻¹) * FreeGroup.mk rest := by
      rw [show (idx, sign) :: rest = [(idx, sign)] ++ rest from rfl, ← FreeGroup.mul_mk]
      congr 1
      cases sign <;> rfl
    rw [hmk, map_mul, hpr]
    cases hidx : (gammaGenEquiv N n₀).symm idx with
    | inl a =>
      cases a with
      | inl i =>
        let g : G := if sign then φG (FreeGroup.of i) else (φG (FreeGroup.of i))⁻¹
        have hg_range : g ∈ φG.range := by
          cases sign
          · exact ⟨(FreeGroup.of i)⁻¹, by simp [g]⟩
          · exact ⟨FreeGroup.of i, by simp [g]⟩
        have hg_len : gWordLen φG g ≤ 1 := by
          cases sign
          · refine (gWordLen_le_of_eq φG (u := (FreeGroup.of i)⁻¹) (by simp [g])).trans ?_
            simp [FreeGroup.toWord_inv]
          · refine (gWordLen_le_of_eq φG (u := FreeGroup.of i) (by simp [g])).trans ?_
            simp
        have hstep : gammaGenHom φG N
            (if sign then FreeGroup.of idx else (FreeGroup.of idx)⁻¹) =
            prHom N 0 (Monoid.Coprod.inl (g, 1)) := by
          have hidx' : idx = gammaGenEquiv N n₀ (Sum.inl (Sum.inl i)) :=
            ((Equiv.symm_apply_eq _).mp hidx)
          subst hidx'
          cases sign
          · simp only [Bool.false_eq_true, ↓reduceIte, map_inv, gammaGenHom_of_left, prHom_inl]
            refine Subtype.ext ?_
            simp only [coe_gammaEmbed, ← map_inv, g]
            rfl
          · simp only [↓reduceIte, gammaGenHom_of_left, prHom_inl]
            refine Subtype.ext ?_
            simp [g]
        refine ⟨1, ((g, 1), bRest) :: pairsRest, ?_, ?_, ?_, ?_⟩
        · rw [hstep, ← map_mul, evalAltRight_inl_mul]
        · simp only [List.length_cons]; omega
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hg_range
          · exact hrange p hp'
        · simp only [List.map_cons, List.sum_cons, List.length_cons]
          omega
      | inr σ =>
        let σ' : AltLetter6 := if sign then σ else σ⁻¹
        have hstep : gammaGenHom φG N
            (if sign then FreeGroup.of idx else (FreeGroup.of idx)⁻¹) =
            prHom N 0 (Monoid.Coprod.inl (1, σ')) := by
          have hidx' : idx = gammaGenEquiv N n₀ (Sum.inl (Sum.inr σ)) :=
            ((Equiv.symm_apply_eq _).mp hidx)
          subst hidx'
          cases sign
          · simp only [Bool.false_eq_true, ↓reduceIte, map_inv, gammaGenHom_of_mid, prHom_inl]
            refine Subtype.ext ?_
            change (tildeAut N 0 (1, σ))⁻¹ = tildeAut N 0 (1, σ⁻¹)
            rw [← map_inv, Prod.inv_mk, inv_one]
          · simp only [↓reduceIte, gammaGenHom_of_mid, prHom_inl]
            rfl
        refine ⟨1, ((1, σ'), bRest) :: pairsRest, ?_, ?_, ?_, ?_⟩
        · rw [hstep, ← map_mul, evalAltRight_inl_mul]
        · simp only [List.length_cons]; omega
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact φG.range.one_mem
          · exact hrange p hp'
        · simp only [List.map_cons, List.sum_cons, List.length_cons, gWordLen_one, zero_add]
          omega
    | inr τ =>
      let τ' : alternatingGroup (Alphabet N 0) := if sign then τ else τ⁻¹
      let b' : BSubgroup N 0 := ⟨bAut N 0 τ', bAut_mem_BSubgroup N 0 τ'⟩
      have hstep : gammaGenHom φG N
          (if sign then FreeGroup.of idx else (FreeGroup.of idx)⁻¹) =
          prHom N 0 (Monoid.Coprod.inr b') := by
        have hidx' : idx = gammaGenEquiv N n₀ (Sum.inr τ) :=
          ((Equiv.symm_apply_eq _).mp hidx)
        subst hidx'
        cases sign
        · simp only [Bool.false_eq_true, ↓reduceIte, map_inv, gammaGenHom_of_right, prHom_inr]
          refine Subtype.ext ?_
          change (bAut N 0 τ)⁻¹ = bAut N 0 τ⁻¹
          rw [← map_inv]
        · simp only [↓reduceIte, gammaGenHom_of_right, prHom_inr]
          rfl
      refine ⟨b' * bRest, pairsRest, ?_, ?_, hrange, ?_⟩
      · rw [hstep, ← map_mul, evalAltRight_mul_inr]
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega

private lemma relabelMulEquiv_mem_levelStabilizer_top_iff {X Y : ℕ → Type*}
    (e : ∀ k, X k ≃ Y k) (n : ℕ) (g : SeqTreeAut X) :
    SeqTreeAut.relabelMulEquiv e g ∈ SeqTreeAut.levelStabilizer ⊤ n ↔
      g ∈ SeqTreeAut.levelStabilizer ⊤ n := by
  simp only [SeqTreeAut.mem_levelStabilizer_iff_forall_fst_le, Subgroup.mem_top, true_and]
  refine ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩
  · have hw := h (SeqTreeWord.relabelEquiv e v) (by simpa using hv)
    rw [SeqTreeAut.relabelMulEquiv_apply, Equiv.symm_apply_apply] at hw
    exact (SeqTreeWord.relabelEquiv e).injective hw
  · rw [SeqTreeAut.relabelMulEquiv_apply,
      h _ (by simpa [SeqTreeWord.relabelEquiv_symm] using hw), Equiv.apply_symm_apply]

private lemma sectionAt_mem_levelStabilizer_top_of_succ {G : Type*} [Group G]
    (N : ResidualChain G) (k n : ℕ) {γ : SeqTreeAut (SeqTreeShift (Alphabet N) k)}
    (hγ : γ ∈ SeqTreeAut.levelStabilizer ⊤ (n + 1)) :
    γ.firstLevelPerm = 1 ∧
      ∀ d : Alphabet N k, sectionAt N k γ d ∈ SeqTreeAut.levelStabilizer ⊤ n := by
  refine ⟨(SeqTreeAut.mem_levelStabilizer_one_iff.mp
    (SeqTreeAut.levelStabilizer_antitone ⊤ (by omega) hγ)).2, fun d ↦ ?_⟩
  rw [Nat.add_comm n 1] at hγ
  have hres := ((SeqTreeAut.mem_levelStabilizer_top_add_iff 1 n γ).mp hγ).2
    (LevelWord.singletonEquiv d)
  rw [SeqTreeAut.restrict_singletonEquiv] at hres
  rw [sectionAt_def]
  exact (relabelMulEquiv_mem_levelStabilizer_top_iff _ n (γ.restrictLetter d)).mpr hres

private lemma bSubgroup_eq_rootedAut {G : Type*} [Group G] (N : ResidualChain G) (k : ℕ)
    (b : BSubgroup N k) : b.1 = SeqTreeAut.rootedAut b.1.firstLevelPerm := by
  obtain ⟨σ, hσ⟩ := (mem_BSubgroup_iff N k).mp b.2
  rw [← hσ, firstLevelPerm_bAut]
  exact eq_of_firstLevelPerm_eq_of_sectionAt_eq N k
    (by simp [SeqTreeAut.firstLevelPerm_rootedAut]) fun d ↦ by simp

private lemma evalAltRight_eq_one_of_mem_levelStabilizer {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (N : ResidualChain G)
    (hN : ∀ n (u : FreeGroup (Fin n₀)), u.toWord.length ≤ n + 1 → φG u ∈ N.N n → φG u = 1) :
    ∀ (m k : ℕ) (bFirst : BSubgroup N k) (pairs : List (HGroup G × BSubgroup N k)),
      pairs.length ≤ m + 1 →
      (∀ p ∈ pairs, p.1.1 ∈ φG.range) →
      (pairs.map fun p ↦ gWordLen φG p.1.1).sum ≤ k + m + 1 →
      (prHom N k (Monoid.Coprod.evalAltRight bFirst pairs)).1 ∈
        SeqTreeAut.levelStabilizer ⊤ (m + 2) →
      (prHom N k (Monoid.Coprod.evalAltRight bFirst pairs)).1 = 1
  | 0, k, bFirst, pairs, hlen, hrange, hwt, hstab => by
    have hfl : (prHom N k (Monoid.Coprod.evalAltRight bFirst pairs)).1.firstLevelPerm = 1 :=
      (SeqTreeAut.mem_levelStabilizer_one_iff.mp
        (SeqTreeAut.levelStabilizer_antitone ⊤ (by omega) hstab)).2
    rcases pairs with _ | ⟨⟨h, b₂⟩, _ | _⟩
    · simp only [Monoid.Coprod.evalAltRight_nil, prHom_inr] at hfl ⊢
      rw [bSubgroup_eq_rootedAut N k bFirst, hfl, map_one]
    · have hmul : (bFirst * b₂).1 = 1 := by
        have hperm : (bFirst * b₂).1.firstLevelPerm = 1 := by
          simpa [Monoid.Coprod.evalAltRight_cons, map_mul, SeqTreeAut.firstLevelPerm_mul,
            firstLevelPerm_tildeAut] using hfl
        rw [bSubgroup_eq_rootedAut N k (bFirst * b₂), hperm, map_one]
      have hconj : (prHom N k (Monoid.Coprod.evalAltRight bFirst [(h, b₂)])).1 =
          bFirst.1 * tildeAut N k h * bFirst.1⁻¹ := by
        simp only [Monoid.Coprod.evalAltRight_cons, Monoid.Coprod.evalAltRight_nil, map_mul,
          prHom_inr, prHom_inl, Subgroup.coe_mul, mul_assoc]
        have hb2 : b₂.1 = bFirst.1⁻¹ := eq_inv_of_mul_eq_one_right hmul
        rw [hb2]
      have htilde : tildeAut N k h ∈ SeqTreeAut.levelStabilizer ⊤ 2 := by
        have hconj' : tildeAut N k h =
            bFirst.1⁻¹ * (prHom N k (Monoid.Coprod.evalAltRight bFirst [(h, b₂)])).1 *
              bFirst.1 := by
          rw [hconj]; group
        rw [hconj']
        have hnorm : (SeqTreeAut.levelStabilizer
            (⊤ : Subgroup (SeqTreeAut (SeqTreeShift (Alphabet N) k))) 2).Normal := inferInstance
        exact hnorm.conj_mem _ hstab bFirst.1⁻¹
      have hy := (sectionAt_mem_levelStabilizer_top_of_succ N k 1 htilde).2 (Sum.inr .y)
      have hz := (sectionAt_mem_levelStabilizer_top_of_succ N k 1 htilde).2 (Sum.inr .z)
      rw [sectionAt_tildeAut_y, SeqTreeAut.mem_levelStabilizer_one_iff,
        SeqTreeAut.firstLevelPerm_rootedAut] at hy
      rw [sectionAt_tildeAut_z, SeqTreeAut.mem_levelStabilizer_one_iff,
        SeqTreeAut.firstLevelPerm_rootedAut] at hz
      have hh2 : h.2 = 1 :=
        (injective_iff_map_eq_one (psiAction N (k + 1))).mp
          (psiAction_injective N (k + 1)) h.2 (Subtype.ext hz.2)
      have hh1_mem : h.1 ∈ N.N (k + 1) :=
        (phiAction_eq_one_iff N (k + 1) h.1).mp (Subtype.ext hy.2)
      obtain ⟨u, hu_eq, hu_len⟩ :=
        exists_word_of_gWordLen φG (hrange (h, b₂) List.mem_cons_self)
      have hu_le : u.toWord.length ≤ (k + 1) + 1 := by
        simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero] at hwt
        dsimp only at hu_len hwt
        omega
      have hh1 : h.1 = 1 := hu_eq ▸ hN (k + 1) u hu_le (hu_eq.symm ▸ hh1_mem)
      have hh : h = 1 := Prod.ext hh1 hh2
      rw [hconj, hh, map_one, mul_one, mul_inv_cancel]
    · simp only [List.length_cons] at hlen; omega
  | m + 1, k, bFirst, pairs, hlen, hrange, hwt, hstab => by
    have hsec := sectionAt_mem_levelStabilizer_top_of_succ N k (m + 2) hstab
    refine eq_of_firstLevelPerm_eq_of_sectionAt_eq N k (hsec.1.trans (by simp)) fun d ↦ ?_
    rw [sectionAt_one]
    obtain ⟨bFirst', blocks, hpr', hbl_len, hfrag⟩ := length_contraction N k bFirst pairs d
    let pairs' : List (HGroup G × BSubgroup N (k + 1)) := blocks.map fun p ↦ (p.1.prod, p.2)
    have hev : (prHom N (k + 1) (Monoid.Coprod.evalAltRight bFirst' pairs')).1 =
        sectionAt N k (prHom N k (Monoid.Coprod.evalAltRight bFirst pairs)).1 d := by
      rw [evalAltRightWords_def] at hpr'
      exact congrArg Subtype.val hpr'
    rw [← hev]
    have hsub : List.Sublist (blocks.flatMap Prod.fst) (pairs.map Prod.fst) :=
      (isFragmentedSubword_iff_sublist _ _).mp hfrag
    have hflat_mem : ∀ x ∈ blocks.flatMap Prod.fst, x.1 ∈ φG.range := fun x hx ↦ by
      obtain ⟨q, hq, hq_eq⟩ := List.mem_map.mp (hsub.mem hx)
      exact hq_eq ▸ hrange q hq
    have hrange' : ∀ p ∈ pairs', p.1.1 ∈ φG.range := by
      intro p hp
      obtain ⟨⟨ws, b⟩, hmem_blk, rfl⟩ := List.mem_map.mp hp
      rw [prod_fst_eq_map_fst]
      exact φG.range.list_prod_mem fun g hg ↦ by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
        exact hflat_mem x (List.mem_flatMap.mpr ⟨(ws, b), hmem_blk, hx⟩)
    have hwt_blocks : (pairs'.map fun p ↦ gWordLen φG p.1.1).sum ≤
        ((blocks.flatMap Prod.fst).map fun x ↦ gWordLen φG x.1).sum :=
      sum_gWordLen_blocks_le φG blocks hflat_mem
    have hwt' : (pairs'.map fun p ↦ gWordLen φG p.1.1).sum ≤ (k + 1) + m + 1 := by
      have hsub_sum := sum_map_le_of_sublist hsub (fun x ↦ gWordLen φG x.1)
      have hpairs_sum : ((pairs.map Prod.fst).map fun x ↦ gWordLen φG x.1).sum =
          (pairs.map fun p ↦ gWordLen φG p.1.1).sum := by
        simp [List.map_map, Function.comp_def]
      omega
    exact evalAltRight_eq_one_of_mem_levelStabilizer φG N hN m (k + 1) bFirst' pairs'
      (by simp only [pairs', List.length_map]; omega)
      hrange' hwt' (hev ▸ hsec.2 d)

/-- **Stabilizer Quotient Criterion:**
a word `w` of length `ℓ` over the finite generating set of `Gamma N 0` represents the trivial
element in `Gamma N 0` iff its image lies in `St_{Gamma N 0}(2ℓ)`. -/
theorem effectiveness_via_stabilizer_quotients {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (N : ResidualChain G)
    (hN : ∀ n (u : FreeGroup (Fin n₀)), u.toWord.length ≤ n + 1 → φG u ∈ N.N n → φG u = 1)
    (w : FreeGroup (Fin (mGamma G N n₀))) :
    gammaGenHom φG N w = 1 ↔
      (gammaGenHom φG N w).1 ∈
        SeqTreeAut.levelStabilizer (Gamma N 0) (2 * w.toWord.length) := by
  constructor
  · intro hw
    rw [hw, Subgroup.coe_one]
    exact (SeqTreeAut.levelStabilizer (Gamma N 0) (2 * w.toWord.length)).one_mem
  · intro hstab
    rcases hw0 : w.toWord.length with _ | m
    · have hw1 : w = 1 := by
        rw [← FreeGroup.mk_toWord (x := w), List.length_eq_zero_iff.mp hw0]
        rfl
      rw [hw1, map_one]
    · obtain ⟨bFirst, pairs, hpr, hlen, hrange, hwt⟩ :=
        evalAltRight_gammaGenHom_of_list φG N w.toWord
      rw [FreeGroup.mk_toWord] at hpr
      rw [hw0] at hlen hwt
      have hstab_top : (prHom N 0 (Monoid.Coprod.evalAltRight bFirst pairs)).1 ∈
          SeqTreeAut.levelStabilizer ⊤ (m + 2) := by
        rw [← hpr]
        exact SeqTreeAut.levelStabilizer_antitone ⊤ (by omega)
          (SeqTreeAut.levelStabilizer_mono le_top (2 * w.toWord.length) hstab)
      have heq1 := evalAltRight_eq_one_of_mem_levelStabilizer φG N hN m 0 bFirst pairs
        (by omega) hrange (by omega) hstab_top
      exact Subtype.ext (hpr.symm ▸ heq1)

/-- `levelHom (2 * w.toWord.length)` form of `effectiveness_via_stabilizer_quotients`. -/
theorem gammaGenHom_eq_one_iff_levelHom_eq_one {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (N : ResidualChain G)
    (hN : ∀ n (u : FreeGroup (Fin n₀)), u.toWord.length ≤ n + 1 → φG u ∈ N.N n → φG u = 1)
    (w : FreeGroup (Fin (mGamma G N n₀))) :
    gammaGenHom φG N w = 1 ↔
      SeqTreeAut.levelHom (2 * w.toWord.length) (gammaGenHom φG N w).1 = 1 := by
  rw [effectiveness_via_stabilizer_quotients φG N hN w,
    SeqTreeAut.mem_levelStabilizer_iff_levelHom]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(gammaGenHom φG N w).2, h⟩⟩

/-! ### 3. Mixed-Radix Level-$m$ Encoding and Computable Tree Action -/

/-- Little-endian mixed-radix decoding of `idx` along radices `sizes`. -/
def decodeMixedRadix : List ℕ → ℕ → List ℕ
  | [], _ => []
  | s :: ss, idx => (idx % s) :: decodeMixedRadix ss (idx / s)

/-- Little-endian mixed-radix encoding of digits `cs` along radices `sizes`. -/
def encodeMixedRadix : List ℕ → List ℕ → ℕ
  | s :: ss, c :: cs => c + s * encodeMixedRadix ss cs
  | _, _ => 0

@[simp]
theorem decodeMixedRadix_nil (idx : ℕ) : decodeMixedRadix [] idx = [] := by rfl

@[simp]
theorem decodeMixedRadix_cons (s : ℕ) (ss : List ℕ) (idx : ℕ) :
    decodeMixedRadix (s :: ss) idx = (idx % s) :: decodeMixedRadix ss (idx / s) := by rfl

@[simp]
theorem encodeMixedRadix_nil_left (cs : List ℕ) : encodeMixedRadix [] cs = 0 := by
  cases cs <;> rfl

@[simp]
theorem encodeMixedRadix_nil_right (sizes : List ℕ) : encodeMixedRadix sizes [] = 0 := by
  cases sizes <;> rfl

@[simp]
theorem encodeMixedRadix_cons (s : ℕ) (ss : List ℕ) (c : ℕ) (cs : List ℕ) :
    encodeMixedRadix (s :: ss) (c :: cs) = c + s * encodeMixedRadix ss cs := by rfl

theorem length_decodeMixedRadix (sizes : List ℕ) (idx : ℕ) :
    (decodeMixedRadix sizes idx).length = sizes.length := by
  induction sizes generalizing idx with
  | nil => rfl
  | cons s ss ih => simp [ih]

theorem forall₂_decodeMixedRadix :
    ∀ (sizes : List ℕ) (idx : ℕ), idx < sizes.prod →
      List.Forall₂ (· < ·) (decodeMixedRadix sizes idx) sizes
  | [], _, _ => List.Forall₂.nil
  | s :: ss, idx, hidx => by
    simp only [List.prod_cons] at hidx
    have hs : 0 < s := Nat.pos_of_ne_zero fun hs0 ↦ by simp [hs0] at hidx
    refine List.Forall₂.cons (Nat.mod_lt idx hs) ?_
    rw [mul_comm] at hidx
    exact forall₂_decodeMixedRadix ss (idx / s) ((Nat.div_lt_iff_lt_mul hs).mpr hidx)

theorem encodeMixedRadix_decodeMixedRadix :
    ∀ (sizes : List ℕ) (idx : ℕ), idx < sizes.prod →
      encodeMixedRadix sizes (decodeMixedRadix sizes idx) = idx
  | [], idx, hidx => by simp only [List.prod_nil] at hidx; simp; omega
  | s :: ss, idx, hidx => by
    simp only [List.prod_cons] at hidx
    have hs : 0 < s := Nat.pos_of_ne_zero fun hs0 ↦ by simp [hs0] at hidx
    have ih := encodeMixedRadix_decodeMixedRadix ss (idx / s)
      ((Nat.div_lt_iff_lt_mul hs).mpr (by rw [mul_comm]; exact hidx))
    simp only [decodeMixedRadix_cons, encodeMixedRadix_cons, ih]
    exact Nat.mod_add_div idx s

theorem encodeMixedRadix_lt :
    ∀ {sizes cs : List ℕ}, List.Forall₂ (· < ·) cs sizes →
      encodeMixedRadix sizes cs < sizes.prod
  | [], [], _ => by simp
  | s :: ss, c :: cs, h => by
    obtain ⟨hcs, htl⟩ := List.forall₂_cons.mp h
    have ih := encodeMixedRadix_lt htl
    simp only [encodeMixedRadix_cons, List.prod_cons]
    nlinarith

theorem decodeMixedRadix_encodeMixedRadix :
    ∀ {sizes cs : List ℕ}, List.Forall₂ (· < ·) cs sizes →
      decodeMixedRadix sizes (encodeMixedRadix sizes cs) = cs
  | [], [], _ => rfl
  | s :: ss, c :: cs, h => by
    obtain ⟨hcs, htl⟩ := List.forall₂_cons.mp h
    have hs : 0 < s := Nat.zero_lt_of_lt hcs
    have ih := decodeMixedRadix_encodeMixedRadix htl
    simp only [encodeMixedRadix_cons, decodeMixedRadix_cons]
    have hmod : (c + s * encodeMixedRadix ss cs) % s = c := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcs]
    have hdiv : (c + s * encodeMixedRadix ss cs) / s = encodeMixedRadix ss cs := by
      rw [Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hcs, zero_add]
    rw [hmod, hdiv, ih]

private lemma foldl_decodeMixedRadix (sizes : List ℕ) (idx : ℕ) (acc : List ℕ) :
    (sizes.foldl (fun (st : ℕ × List ℕ) (s : ℕ) ↦ (st.1 / s, (st.1 % s) :: st.2))
      (idx, acc)).2.reverse = acc.reverse ++ decodeMixedRadix sizes idx := by
  induction sizes generalizing idx acc with
  | nil => simp
  | cons s ss ih =>
    rw [List.foldl_cons, ih]
    simp [List.append_assoc]

theorem primrec₂_decodeMixedRadix : Primrec₂ decodeMixedRadix := by
  let step : (List ℕ × ℕ) → (ℕ × List ℕ) × ℕ → ℕ × List ℕ := fun _ q ↦
    (q.1.1 / q.2, (q.1.1 % q.2) :: q.1.2)
  have hstep : Primrec₂ step :=
    (Primrec.pair
      (Primrec.nat_div.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))
      (Primrec.list_cons.comp
        (Primrec.nat_mod.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))).to₂
  have hfold : Primrec fun p : List ℕ × ℕ ↦
      (p.1.foldl (fun st s ↦ (st.1 / s, (st.1 % s) :: st.2)) (p.2, ([] : List ℕ))).2.reverse :=
    Primrec.list_reverse.comp (Primrec.snd.comp
      (Primrec.list_foldl Primrec.fst (Primrec.snd.pair (Primrec.const ([] : List ℕ))) hstep))
  exact hfold.to₂.of_eq fun sizes idx ↦ by
    rw [foldl_decodeMixedRadix sizes idx []]; simp

private lemma foldl_encodeMixedRadix (sizes cs : List ℕ) (pow acc : ℕ) :
    (sizes.foldl (fun (st : List ℕ × ℕ × ℕ) (s : ℕ) ↦
      List.casesOn st.1 ([], st.2.1 * s, st.2.2)
        fun c rem ↦ (rem, st.2.1 * s, st.2.2 + c * st.2.1)) (cs, pow, acc)).2.2 =
      acc + pow * encodeMixedRadix sizes cs := by
  induction sizes generalizing cs pow acc with
  | nil => simp
  | cons s ss ih =>
    cases cs with
    | nil =>
      rw [List.foldl_cons]
      dsimp only
      rw [ih, encodeMixedRadix_nil_right]
      simp
    | cons c cs' =>
      rw [List.foldl_cons]
      dsimp only
      rw [ih, encodeMixedRadix_cons]
      ring

theorem primrec₂_encodeMixedRadix : Primrec₂ encodeMixedRadix := by
  let step : (List ℕ × List ℕ) → (List ℕ × ℕ × ℕ) × ℕ → List ℕ × ℕ × ℕ := fun _ q ↦
    List.casesOn q.1.1 ([], q.1.2.1 * q.2, q.1.2.2)
      fun c rem ↦ (rem, q.1.2.1 * q.2, q.1.2.2 + c * q.1.2.1)
  have hstep : Primrec₂ step := by
    refine (Primrec.list_casesOn (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.pair (Primrec.const ([] : List ℕ))
        (Primrec.pair
          (Primrec.nat_mul.comp
            (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
            (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))))
      (Primrec.pair (Primrec.snd.comp Primrec.snd)
        (Primrec.pair
          (Primrec.nat_mul.comp
            (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
            (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.nat_add.comp
            (Primrec.snd.comp (Primrec.snd.comp
              (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
            (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
              (Primrec.fst.comp (Primrec.snd.comp
                (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))))))).to₂).to₂
  have hfold : Primrec fun p : List ℕ × List ℕ ↦
      (p.1.foldl (fun st s ↦ List.casesOn st.1 ([], st.2.1 * s, st.2.2)
        fun c rem ↦ (rem, st.2.1 * s, st.2.2 + c * st.2.1)) (p.2, 1, 0)).2.2 :=
    Primrec.snd.comp (Primrec.snd.comp
      (Primrec.list_foldl Primrec.fst
        (Primrec.snd.pair (Primrec.const (1, 0))) hstep))
  exact hfold.to₂.of_eq fun sizes cs ↦ by
    rw [foldl_encodeMixedRadix sizes cs 1 0]; simp

private lemma getElem_decodeMixedRadix_lt {sizes : List ℕ} {idx : ℕ} (hidx : idx < sizes.prod)
    {i : ℕ} (hi : i < sizes.length) :
    (decodeMixedRadix sizes idx)[i]'(by simp [length_decodeMixedRadix, hi]) < sizes[i] := by
  have h := (List.forall₂_iff_get.mp (forall₂_decodeMixedRadix sizes idx hidx)).2 i
    (by simp [length_decodeMixedRadix, hi]) hi
  simpa only [List.get_eq_getElem] using h

private lemma cast_alphabet_cancel {G : Type*} [Group G] (N : ResidualChain G)
    {a b : ℕ} (h : a = b) (x : Alphabet N a) :
    Equiv.cast (congrArg (Alphabet N) h.symm) (Equiv.cast (congrArg (Alphabet N) h) x) = x := by
  subst h; rfl

private lemma cast_alphabet_inr {G : Type*} [Group G] (N : ResidualChain G)
    {a b : ℕ} (hab : a = b) (e : Extra5) :
    Equiv.cast (congrArg (Alphabet N) hab) (Sum.inr e : Alphabet N a) = Sum.inr e := by
  subst hab; rfl

private lemma cast_perm_apply {F : ℕ → Type*} {a b : ℕ} (hab : a = b)
    (p : ∀ n, Equiv.Perm (F n)) (x : F a) :
    Equiv.cast (congrArg F hab) (p a x) = p b (Equiv.cast (congrArg F hab) x) := by
  subst hab; rfl

private lemma seqTreeWord_snd_eq {X : ℕ → Type*} {u v : SeqTreeWord X} (h : u = v) (i : ℕ)
    (hiu : i < u.1) (hiv : i < v.1) : u.2 ⟨i, hiu⟩ = v.2 ⟨i, hiv⟩ := by
  subst h; rfl

/-- Canonical mixed-radix bijection between `LevelWord (SeqTreeShift (Alphabet N) 0) m` and
`Fin ((List.range m).map (fun k ↦ size k + 5)).prod`. -/
noncomputable def levelWordEquivFin {G : Type*} [Group G] (N : ResidualChain G)
    (size : ℕ → ℕ) (α : ∀ n, Alphabet N n ≃ Fin (size n + 5)) (m : ℕ) :
    LevelWord (SeqTreeShift (Alphabet N) 0) m ≃
      Fin ((List.range m).map fun k ↦ size k + 5).prod where
  toFun w :=
    let sizes := (List.range m).map fun k ↦ size k + 5
    let cs : List ℕ := List.ofFn fun i : Fin m ↦
      (α i.1 (Equiv.cast (congrArg (Alphabet N) (Nat.zero_add i.1)) (w i))).1
    have hcs : List.Forall₂ (· < ·) cs sizes := List.forall₂_iff_get.mpr
      ⟨by simp [cs, sizes], fun j hj₁ hj₂ ↦ by
        have hjm : j < m := by simpa [cs] using hj₁
        simp only [List.get_eq_getElem, cs, sizes, List.getElem_ofFn, List.getElem_map,
          List.getElem_range]
        exact (α j _).2⟩
    ⟨encodeMixedRadix sizes cs, encodeMixedRadix_lt hcs⟩
  invFun idx i :=
    let sizes := (List.range m).map fun k ↦ size k + 5
    have hi : i.1 < sizes.length := by simp [sizes, i.2]
    have hlt : (decodeMixedRadix sizes idx.1)[i.1]'(by simp [length_decodeMixedRadix, hi]) <
        size i.1 + 5 := by
      have h := getElem_decodeMixedRadix_lt idx.2 hi
      simpa [sizes] using h
    Equiv.cast (congrArg (Alphabet N) (Nat.zero_add i.1).symm)
      ((α i.1).symm ⟨(decodeMixedRadix sizes idx.1)[i.1]'
        (by simp [length_decodeMixedRadix, hi]), hlt⟩)
  left_inv w := by
    funext i
    dsimp only
    let sizes := (List.range m).map fun k ↦ size k + 5
    let cs : List ℕ := List.ofFn fun j : Fin m ↦
      (α j.1 (Equiv.cast (congrArg (Alphabet N) (Nat.zero_add j.1)) (w j))).1
    have hcs : List.Forall₂ (· < ·) cs sizes := List.forall₂_iff_get.mpr
      ⟨by simp [cs, sizes], fun j hj₁ _ ↦ by
        have hjm : j < m := by simpa [cs] using hj₁
        simp only [List.get_eq_getElem, cs, sizes, List.getElem_ofFn, List.getElem_map,
          List.getElem_range]
        exact (α j _).2⟩
    have hdec := decodeMixedRadix_encodeMixedRadix hcs
    have hget : (decodeMixedRadix sizes (encodeMixedRadix sizes cs))[i.1]'
        (by simp [length_decodeMixedRadix, sizes, i.2]) = cs[i.1]'(by simp [cs, i.2]) := by
      simp_rw [hdec]
    have hfin : (⟨(decodeMixedRadix sizes (encodeMixedRadix sizes cs))[i.1]'
        (by simp [length_decodeMixedRadix, sizes, i.2]), by
          have hi : i.1 < sizes.length := by simp [sizes]
          have hlt := getElem_decodeMixedRadix_lt (encodeMixedRadix_lt hcs) hi
          simpa [sizes] using hlt⟩ : Fin (size i.1 + 5)) =
        α i.1 (Equiv.cast (congrArg (Alphabet N) (Nat.zero_add i.1)) (w i)) := by
      apply Fin.ext
      dsimp only
      rw [hget]
      simp [cs]
    rw [hfin, Equiv.symm_apply_apply]
    exact cast_alphabet_cancel N (Nat.zero_add i.1) (w i)
  right_inv idx := by
    apply Fin.ext
    dsimp only
    let sizes := (List.range m).map fun k ↦ size k + 5
    have hcs : (List.ofFn fun i : Fin m ↦
        (α i.1 (Equiv.cast (congrArg (Alphabet N) (Nat.zero_add i.1))
          (Equiv.cast (congrArg (Alphabet N) (Nat.zero_add i.1).symm)
            ((α i.1).symm ⟨(decodeMixedRadix sizes idx.1)[i.1]'
              (by simp [length_decodeMixedRadix, sizes]), by
                have hi : i.1 < sizes.length := by simp [sizes]
                have hlt := getElem_decodeMixedRadix_lt idx.2 hi
                simpa [sizes] using hlt⟩)))).1) =
        decodeMixedRadix sizes idx.1 := by
      refine List.ext_getElem (by simp [length_decodeMixedRadix, sizes]) fun j hj₁ hj₂ ↦ ?_
      have hjm : j < m := by simpa using hj₁
      simp only [List.getElem_ofFn]
      rw [cast_alphabet_cancel N (Nat.zero_add j).symm, Equiv.apply_symm_apply]
    rw [hcs]
    exact encodeMixedRadix_decodeMixedRadix sizes idx.1 idx.2

private def coordList {G : Type*} [Group G] (N : ResidualChain G) (size : ℕ → ℕ)
    (α : ∀ n, Alphabet N n ≃ Fin (size n + 5)) {m : ℕ}
    (w : LevelWord (SeqTreeShift (Alphabet N) 0) m) : List ℕ :=
  List.ofFn fun i : Fin m ↦
    (α i.1 (Equiv.cast (congrArg (Alphabet N) (Nat.zero_add i.1)) (w i))).1

private def bListAction (table0 : List ℕ) (cs : List ℕ) : List ℕ :=
  List.casesOn cs [] fun c rest ↦ table0.getD c 0 :: rest

private lemma bListAction_nil (table0 : List ℕ) : bListAction table0 [] = [] := rfl

private lemma bListAction_cons (table0 : List ℕ) (c : ℕ) (rest : List ℕ) :
    bListAction table0 (c :: rest) = table0.getD c 0 :: rest := rfl

private lemma primrec₂_bListAction : Primrec₂ bListAction :=
  (Primrec.list_casesOn Primrec.snd (Primrec.const ([] : List ℕ))
    (Primrec.list_cons.comp
      ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).to₂.of_eq fun _ b ↦ by cases b <;> rfl

private def tildeActionAt (size : ℕ → ℕ) (permAt : ℕ → List ℕ) (targetOffset : ℕ)
    (cs : List ℕ) (j : ℕ) : ℕ :=
  if j = 0 then cs.getD 0 0
  else
    let k := j - 1
    if (∀ r ∈ List.range k, cs.getD r 0 = size r) ∧ cs.getD k 0 = size k + targetOffset
    then (permAt j).getD (cs.getD j 0) 0
    else cs.getD j 0

private def tildeListAction (size : ℕ → ℕ) (permAt : ℕ → List ℕ) (targetOffset : ℕ)
    (cs : List ℕ) : List ℕ :=
  (List.range cs.length).map (tildeActionAt size permAt targetOffset cs)

private lemma computable_tildeListAction {size : ℕ → ℕ} {permAt : ℕ → List ℕ}
    (hsize : Computable size) (hpermAt : Computable permAt) (targetOffset : ℕ) :
    Computable (tildeListAction size permAt targetOffset) := by
  classical
  have hget0 : Computable fun p : List ℕ × ℕ ↦ p.1.getD 0 0 :=
    (Primrec.list_getD 0).to_comp.comp Computable.fst (Computable.const 0)
  have hgetj : Computable fun p : List ℕ × ℕ ↦ p.1.getD p.2 0 :=
    (Primrec.list_getD 0).to_comp.comp Computable.fst Computable.snd
  have hk : Computable fun p : List ℕ × ℕ ↦ p.2 - 1 :=
    Primrec.nat_sub.to_comp.comp Computable.snd (Computable.const 1)
  have hgetk : Computable fun p : List ℕ × ℕ ↦ p.1.getD (p.2 - 1) 0 :=
    (Primrec.list_getD 0).to_comp.comp Computable.fst hk
  have hcond_all : ComputablePred fun p : List ℕ × ℕ ↦
      ∀ r ∈ List.range (p.2 - 1), p.1.getD r 0 = size r :=
    ComputablePred.forall_mem_list (Primrec.list_range.to_comp.comp hk)
      (Computable.computablePred_eq
        ((Primrec.list_getD 0).to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd)
        (hsize.comp Computable.snd))
  have hcond_eq : ComputablePred fun p : List ℕ × ℕ ↦
      p.1.getD (p.2 - 1) 0 = size (p.2 - 1) + targetOffset :=
    Computable.computablePred_eq hgetk
      (Primrec.nat_add.to_comp.comp (hsize.comp hk) (Computable.const targetOffset))
  have hcond_and : Computable fun p : List ℕ × ℕ ↦
      decide ((∀ r ∈ List.range (p.2 - 1), p.1.getD r 0 = size r) ∧
        p.1.getD (p.2 - 1) 0 = size (p.2 - 1) + targetOffset) :=
    (Primrec.and.to_comp.comp hcond_all.decide hcond_eq.decide).of_eq fun p ↦ by simp
  have hperm : Computable fun p : List ℕ × ℕ ↦ (permAt p.2).getD (p.1.getD p.2 0) 0 :=
    (Primrec.list_getD 0).to_comp.comp (hpermAt.comp Computable.snd) hgetj
  have hinner : Computable fun p : List ℕ × ℕ ↦
      if (∀ r ∈ List.range (p.2 - 1), p.1.getD r 0 = size r) ∧
          p.1.getD (p.2 - 1) 0 = size (p.2 - 1) + targetOffset
      then (permAt p.2).getD (p.1.getD p.2 0) 0 else p.1.getD p.2 0 :=
    (Computable.cond hcond_and hperm hgetj).of_eq fun p ↦ by simp [Bool.cond_eq_ite]
  have hstep : Computable₂ (tildeActionAt size permAt targetOffset) :=
    Computable₂.mk <|
      (Computable.cond (Computable.computablePred_eq Computable.snd (Computable.const 0)).decide
        hget0 hinner).of_eq fun p ↦ by
          dsimp only [tildeActionAt]; simp [Bool.cond_eq_ite]
  exact Computable.list_map (Primrec.list_range.to_comp.comp Computable.list_length) hstep

private def permListOfAction (size : ℕ → ℕ) (step : List ℕ → List ℕ) (m : ℕ) : List ℕ :=
  let sizes := (List.range m).map fun k ↦ size k + 5
  (List.range sizes.prod).map fun x ↦ encodeMixedRadix sizes (step (decodeMixedRadix sizes x))

private lemma computable_permListOfAction {size : ℕ → ℕ} {step : List ℕ → List ℕ}
    (hsize : Computable size) (hstep : Computable step) :
    Computable (permListOfAction size step) := by
  have hsizes : Computable fun m ↦ (List.range m).map fun k ↦ size k + 5 :=
    Computable.list_map Primrec.list_range.to_comp
      (Primrec.nat_add.to_comp.comp (hsize.comp Computable.snd) (Computable.const 5)).to₂
  have hprod : Computable fun m ↦ ((List.range m).map fun k ↦ size k + 5).prod :=
    Computable.list_prod hsizes
  have hfn : Computable₂ fun (m : ℕ) (x : ℕ) ↦
      let sizes := (List.range m).map fun k ↦ size k + 5
      encodeMixedRadix sizes (step (decodeMixedRadix sizes x)) :=
    (primrec₂_encodeMixedRadix.to_comp.comp (hsizes.comp Computable.fst)
      (hstep.comp (primrec₂_decodeMixedRadix.to_comp.comp
        (hsizes.comp Computable.fst) Computable.snd))).to₂
  exact (Computable.list_map (Primrec.list_range.to_comp.comp hprod) hfn).of_eq fun _ ↦ rfl

private lemma decodeFinList_permListOfAction {G : Type*} [Group G] (N : ResidualChain G)
    (size : ℕ → ℕ) (α : ∀ n, Alphabet N n ≃ Fin (size n + 5))
    (g : SeqTreeAut (SeqTreeShift (Alphabet N) 0)) (step : List ℕ → List ℕ)
    (hact : ∀ (m : ℕ) (w : LevelWord (SeqTreeShift (Alphabet N) 0) m),
      coordList N size α (g • w) = step (coordList N size α w)) (m : ℕ) :
    Equiv.Perm.decodeFinList ((List.range m).map fun k ↦ size k + 5).prod
        (permListOfAction size step m) =
      some ((levelWordEquivFin N size α m).permCongr (SeqTreeAut.levelHom m g)) := by
  rw [Equiv.Perm.decodeFinList_eq_some_iff]
  let sizes := (List.range m).map fun k ↦ size k + 5
  have hlen_p : (permListOfAction size step m).length = sizes.prod := by
    simp [permListOfAction, sizes]
  refine List.ext_getElem (by simp [hlen_p, sizes]) fun x hx₁ hx₂ ↦ ?_
  have hx_lt : x < sizes.prod := by simpa using hx₁
  rw [Equiv.Perm.getElem_encodeFinList]
  have hget_p : (permListOfAction size step m)[x]'hx₂ =
      encodeMixedRadix sizes (step (decodeMixedRadix sizes x)) := by
    simp only [permListOfAction]
    rw [List.getElem_map, List.getElem_range]
  rw [hget_p]
  dsimp only [Equiv.permCongr_apply]
  change (levelWordEquivFin N size α m
    (g • (levelWordEquivFin N size α m).symm ⟨x, hx_lt⟩)).1 = _
  set w := (levelWordEquivFin N size α m).symm ⟨x, hx_lt⟩
  have hcoord_w : coordList N size α w = decodeMixedRadix sizes x := by
    refine List.ext_getElem (by simp [coordList, length_decodeMixedRadix, sizes]) fun i hi₁ hi₂ ↦ ?_
    have him : i < m := by simpa [coordList] using hi₁
    simp only [coordList, List.getElem_ofFn, w, levelWordEquivFin, Equiv.coe_fn_symm_mk]
    rw [cast_alphabet_cancel N (Nat.zero_add i).symm, Equiv.apply_symm_apply]
  change encodeMixedRadix sizes (coordList N size α (g • w)) =
    encodeMixedRadix sizes (step (decodeMixedRadix sizes x))
  rw [hact m w, hcoord_w]

private lemma bAut_eq_rootedAut_local {G : Type*} [Group G] (N : ResidualChain G) (k : ℕ)
    (τ : alternatingGroup (Alphabet N k)) :
    bAut N k τ = SeqTreeAut.rootedAut (τ : Equiv.Perm (Alphabet N k)) :=
  eq_of_firstLevelPerm_eq_of_sectionAt_eq N k (by simp) fun d ↦ by simp

private lemma coordList_bAut {G : Type*} [Group G] (N : ResidualChain G) (size : ℕ → ℕ)
    (α : ∀ n, Alphabet N n ≃ Fin (size n + 5))
    (τ : alternatingGroup (Alphabet N 0)) (m : ℕ)
    (w : LevelWord (SeqTreeShift (Alphabet N) 0) m) :
    coordList N size α (bAut N 0 τ • w) =
      bListAction (Equiv.Perm.encodeFinList ((α 0).permCongr (τ : Equiv.Perm (Alphabet N 0))))
        (coordList N size α w) := by
  rcases m with _ | m'
  · simp [coordList, bListAction_nil]
  · let t := Equiv.Perm.encodeFinList ((α 0).permCongr (τ : Equiv.Perm (Alphabet N 0)))
    let u : SeqTreeWord (SeqTreeShift (Alphabet N) 0) := ⟨m' + 1, w⟩
    have hact : (⟨m' + 1, bAut N 0 τ • w⟩ : SeqTreeWord (SeqTreeShift (Alphabet N) 0)) =
        SeqTreeWord.cons (X := SeqTreeShift (Alphabet N) 0)
          (τ.1 (w ⟨0, Nat.succ_pos m'⟩)) (u.drop 1) := by
      have hu0 : u.1 ≠ 0 := Nat.succ_ne_zero m'
      have hu_eq : u = SeqTreeWord.cons (X := SeqTreeShift (Alphabet N) 0)
          (w ⟨0, Nat.succ_pos m'⟩) (u.drop 1) :=
        (SeqTreeWord.cons_head_drop_one (u := u) hu0).symm
      rw [SeqTreeAut.mk_smul_levelWord]
      change (bAut N 0 τ) u = _
      conv_lhs => rw [hu_eq]
      rw [bAut_eq_rootedAut_local, SeqTreeAut.rootedAut_cons]
    have hv_len : (SeqTreeWord.cons (X := SeqTreeShift (Alphabet N) 0)
        (τ.1 (w ⟨0, Nat.succ_pos m'⟩)) (u.drop 1)).1 = 1 + m' := by
      simp [u]
    have hsmul0 : (bAut N 0 τ • w) ⟨0, Nat.succ_pos m'⟩ = τ.1 (w ⟨0, Nat.succ_pos m'⟩) := by
      have h0 : 0 < (SeqTreeWord.cons (X := SeqTreeShift (Alphabet N) 0)
          (τ.1 (w ⟨0, Nat.succ_pos m'⟩)) (u.drop 1)).1 := by rw [hv_len]; omega
      exact (seqTreeWord_snd_eq hact 0 (Nat.succ_pos m') h0).trans
        (SeqTreeWord.append_snd_lt _ _ h0 Nat.one_pos)
    have hsmul_succ : ∀ (r : ℕ) (hr : r < m'),
        (bAut N 0 τ • w) ⟨r + 1, by omega⟩ = w ⟨r + 1, by omega⟩ := by
      intro r hr
      have h1r_lhs : 1 + r < (⟨m' + 1, bAut N 0 τ • w⟩ :
          SeqTreeWord (SeqTreeShift (Alphabet N) 0)).1 := by dsimp; omega
      have h1r_rhs : 1 + r < (SeqTreeWord.cons (X := SeqTreeShift (Alphabet N) 0)
          (τ.1 (w ⟨0, Nat.succ_pos m'⟩)) (u.drop 1)).1 := by rw [hv_len]; omega
      have h1r : (bAut N 0 τ • w) ⟨1 + r, by omega⟩ = w ⟨1 + r, by omega⟩ :=
        (seqTreeWord_snd_eq hact (1 + r) h1r_lhs h1r_rhs).trans
          (SeqTreeWord.append_snd_add _ _ r h1r_rhs)
      rw [← LevelWord.cast_apply (bAut N 0 τ • w) (Nat.add_comm r 1) (by omega) (by omega),
        ← LevelWord.cast_apply w (Nat.add_comm r 1) (by omega) (by omega), h1r]
    have hlen_lhs : (coordList N size α (bAut N 0 τ • w)).length = m' + 1 := by
      simp [coordList]
    have hlen_rhs : (bListAction t (coordList N size α w)).length = m' + 1 := by
      simp [coordList, List.ofFn_succ, bListAction_cons]
    refine List.ext_getElem (hlen_lhs.trans hlen_rhs.symm) fun k hk₁ hk₂ ↦ ?_
    have hk_m : k < m' + 1 := hlen_lhs ▸ hk₁
    have hget_lhs : (coordList N size α (bAut N 0 τ • w))[k]'hk₁ =
        (α k (Equiv.cast (congrArg (Alphabet N) (Nat.zero_add k))
          ((bAut N 0 τ • w) ⟨k, hk_m⟩))).1 := by
      simp only [coordList, List.getElem_ofFn]
    rw [hget_lhs]
    rcases k with _ | r
    · have hsmul0_cast : Equiv.cast (congrArg (Alphabet N) (Nat.zero_add 0))
          ((bAut N 0 τ • w) ⟨0, hk_m⟩) =
          τ.1 (Equiv.cast (congrArg (Alphabet N) (Nat.zero_add 0))
            (w ⟨0, Nat.succ_pos m'⟩)) := by
        rw [hsmul0]; rfl
      have hget_rhs : (bListAction t (coordList N size α w))[0]'hk₂ =
          t.getD (α 0 (Equiv.cast (congrArg (Alphabet N) (Nat.zero_add 0))
            (w ⟨0, Nat.succ_pos m'⟩))).1 0 := by
        simp only [coordList, List.ofFn_succ, bListAction_cons, List.getElem_cons_zero]
        rfl
      rw [hget_rhs, hsmul0_cast]
      have hlt : (α 0 (Equiv.cast (congrArg (Alphabet N) (Nat.zero_add 0))
          (w ⟨0, Nat.succ_pos m'⟩))).1 < t.length := by simp [t]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      simp [t, Equiv.Perm.getElem_encodeFinList, Equiv.permCongr_apply]
    · have hr : r < m' := by omega
      have hget_rhs : (bListAction t (coordList N size α w))[r + 1]'hk₂ =
          (α (r + 1) (Equiv.cast (congrArg (Alphabet N) (Nat.zero_add (r + 1)))
            (w ⟨r + 1, hk_m⟩))).1 := by
        simp [coordList, List.ofFn_succ, bListAction_cons]
      rw [hget_rhs, hsmul_succ r hr]

private lemma coordList_tildeAut {G : Type*} [Group G] (N : ResidualChain G) (size : ℕ → ℕ)
    (α : ∀ n, Alphabet N n ≃ Fin (size n + 5))
    (hα_inr : ∀ n (e : Extra5), (α n (Sum.inr e)).1 =
      size n + match e with | .x => 0 | .y => 1 | .z => 2 | .p => 3 | .q => 4)
    (h : HGroup G) (permAt : ℕ → List ℕ) (targetOffset : ℕ)
    (htarg : (targetOffset = 1 ∧ h.2 = 1 ∧
        ∀ k, Equiv.Perm.decodeFinList (size k + 5) (permAt k) =
          some ((α k).permCongr (phiAction N k h.1 : Equiv.Perm (Alphabet N k)))) ∨
      (targetOffset = 2 ∧ h.1 = 1 ∧
        ∀ k, Equiv.Perm.decodeFinList (size k + 5) (permAt k) =
          some ((α k).permCongr (psiAction N k h.2 : Equiv.Perm (Alphabet N k)))))
    (m : ℕ) (w : LevelWord (SeqTreeShift (Alphabet N) 0) m) :
    coordList N size α (tildeAut N 0 h • w) =
      tildeListAction size permAt targetOffset (coordList N size α w) := by
  classical
  have hcs_len : (coordList N size α w).length = m := by simp [coordList]
  have hget : ∀ (j : ℕ) (hj : j < m),
      (coordList N size α w).getD j 0 =
        (α j (Equiv.cast (congrArg (Alphabet N) (Nat.zero_add j)) (w ⟨j, hj⟩))).1 := by
    intro j hj
    have hjc : j < (coordList N size α w).length := hcs_len.symm ▸ hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjc, Option.getD_some]
    simp [coordList]
  have h_eq_inr : ∀ (j : ℕ) (hj : j < m) (e : Extra5),
      (coordList N size α w).getD j 0 =
          size j + (match e with | .x => 0 | .y => 1 | .z => 2 | .p => 3 | .q => 4) ↔
        w ⟨j, hj⟩ = Sum.inr e := fun j hj e ↦ by
    rw [hget j hj, ← hα_inr j e, Fin.val_eq_val, (α j).injective.eq_iff]
    constructor
    · intro hcast
      apply (Equiv.cast (congrArg (Alphabet N) (Nat.zero_add j))).injective
      rw [hcast, cast_alphabet_inr N (Nat.zero_add j) e]
    · intro hwj
      rw [hwj, cast_alphabet_inr N (Nat.zero_add j) e]
  refine List.ext_getElem (by simp [coordList, tildeListAction]) fun j hj _ ↦ ?_
  have hjm : j < m := by simpa [coordList] using hj
  simp only [coordList, tildeListAction, List.getElem_ofFn, List.getElem_map, List.getElem_range]
  change (α j (Equiv.cast (congrArg (Alphabet N) (Nat.zero_add j))
      ((tildeAut N 0 h • w) ⟨j, hjm⟩))).1 =
    tildeActionAt size permAt targetOffset (coordList N size α w) j
  rcases j with _ | k
  · simp only [tildeActionAt, ↓reduceIte]
    rw [tildeAut_smul_zero N 0 m h w hjm, hget 0 hjm]
  · simp only [tildeActionAt, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    have hk_m : k < m := Nat.lt_of_succ_lt hjm
    have hall_iff : (∀ r ∈ List.range k, (coordList N size α w).getD r 0 = size r) ↔
        ∀ r : Fin m, r.1 < k → w r = Sum.inr .x := by
      constructor
      · intro hr ⟨r, hrm⟩ hrk
        exact (h_eq_inr r hrm .x).mp (by simpa using hr r (List.mem_range.mpr hrk))
      · intro hr r hrk
        have hrm : r < m := (List.mem_range.mp hrk).trans hk_m
        exact (h_eq_inr r hrm .x).mpr (hr ⟨r, hrm⟩ (List.mem_range.mp hrk))
    have hperm_getD : ∀ (σ : Equiv.Perm (Alphabet N (k + 1))),
        Equiv.Perm.decodeFinList (size (k + 1) + 5) (permAt (k + 1)) =
          some ((α (k + 1)).permCongr σ) →
        (permAt (k + 1)).getD ((coordList N size α w).getD (k + 1) 0) 0 =
          (α (k + 1) (σ (Equiv.cast (congrArg (Alphabet N) (Nat.zero_add (k + 1)))
            (w ⟨k + 1, hjm⟩)))).1 := fun σ hdec ↦ by
      have henc : permAt (k + 1) = Equiv.Perm.encodeFinList ((α (k + 1)).permCongr σ) :=
        (Equiv.Perm.decodeFinList_eq_some_iff.mp hdec).symm
      rw [henc, hget (k + 1) hjm]
      have hlt : (α (k + 1) (Equiv.cast (congrArg (Alphabet N) (Nat.zero_add (k + 1)))
          (w ⟨k + 1, hjm⟩))).1 <
          (Equiv.Perm.encodeFinList ((α (k + 1)).permCongr σ)).length := by
        simp
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
        Equiv.Perm.getElem_encodeFinList]
      simp [Equiv.permCongr_apply]
    by_cases hall : ∀ r : Fin m, r.1 < k → w r = Sum.inr .x
    · rcases htarg with ⟨rfl, hh2, hdec⟩ | ⟨rfl, hh1, hdec⟩
      · by_cases hy : w ⟨k, hk_m⟩ = Sum.inr .y
        · have hL : (tildeAut N 0 h • w) ⟨k + 1, hjm⟩ =
              (phiAction N (0 + (k + 1)) h.1 : Equiv.Perm (Alphabet N (0 + (k + 1))))
                (w ⟨k + 1, hjm⟩) := by
            rw [tildeAut_smul_succ N 0 m h w k hjm]; dsimp only; split_ifs; rfl
          have hRc : (∀ r ∈ List.range k, (coordList N size α w).getD r 0 = size r) ∧
              (coordList N size α w).getD k 0 = size k + 1 :=
            ⟨hall_iff.mpr hall, (h_eq_inr k hk_m .y).mpr hy⟩
          have hR : (if (∀ r ∈ List.range k, (coordList N size α w).getD r 0 = size r) ∧
                (coordList N size α w).getD k 0 = size k + 1
              then (permAt (k + 1)).getD ((coordList N size α w).getD (k + 1) 0) 0
              else (coordList N size α w).getD (k + 1) 0) =
              (permAt (k + 1)).getD ((coordList N size α w).getD (k + 1) 0) 0 := by
            split_ifs; rfl
          rw [hL, hR, hperm_getD _ (hdec (k + 1)),
            cast_perm_apply (F := Alphabet N) (Nat.zero_add (k + 1))
              (fun n ↦ (phiAction N n h.1 : Equiv.Perm (Alphabet N n)))]
        · have hL : (tildeAut N 0 h • w) ⟨k + 1, hjm⟩ = w ⟨k + 1, hjm⟩ := by
            rw [tildeAut_smul_succ N 0 m h w k hjm]; dsimp only
            split_ifs <;> first | rfl | simp [hh2]
          have hRn : ¬ ((∀ r ∈ List.range k, (coordList N size α w).getD r 0 = size r) ∧
              (coordList N size α w).getD k 0 = size k + 1) :=
            fun hc ↦ hy ((h_eq_inr k hk_m .y).mp hc.2)
          have hR : (if (∀ r ∈ List.range k, (coordList N size α w).getD r 0 = size r) ∧
                (coordList N size α w).getD k 0 = size k + 1
              then (permAt (k + 1)).getD ((coordList N size α w).getD (k + 1) 0) 0
              else (coordList N size α w).getD (k + 1) 0) =
              (coordList N size α w).getD (k + 1) 0 := by
            split_ifs; rfl
          rw [hL, hR, hget (k + 1) hjm]
      · by_cases hz : w ⟨k, hk_m⟩ = Sum.inr .z
        · have hne_y : w ⟨k, hk_m⟩ ≠ Sum.inr .y := by rw [hz]; simp
          have hL : (tildeAut N 0 h • w) ⟨k + 1, hjm⟩ =
              (psiAction N (0 + (k + 1)) h.2 : Equiv.Perm (Alphabet N (0 + (k + 1))))
                (w ⟨k + 1, hjm⟩) := by
            rw [tildeAut_smul_succ N 0 m h w k hjm]; dsimp only; split_ifs; rfl
          have hRc : (∀ r ∈ List.range k, (coordList N size α w).getD r 0 = size r) ∧
              (coordList N size α w).getD k 0 = size k + 2 :=
            ⟨hall_iff.mpr hall, (h_eq_inr k hk_m .z).mpr hz⟩
          have hR : (if (∀ r ∈ List.range k, (coordList N size α w).getD r 0 = size r) ∧
                (coordList N size α w).getD k 0 = size k + 2
              then (permAt (k + 1)).getD ((coordList N size α w).getD (k + 1) 0) 0
              else (coordList N size α w).getD (k + 1) 0) =
              (permAt (k + 1)).getD ((coordList N size α w).getD (k + 1) 0) 0 := by
            split_ifs; rfl
          rw [hL, hR, hperm_getD _ (hdec (k + 1)),
            cast_perm_apply (F := Alphabet N) (Nat.zero_add (k + 1))
              (fun n ↦ (psiAction N n h.2 : Equiv.Perm (Alphabet N n)))]
        · have hL : (tildeAut N 0 h • w) ⟨k + 1, hjm⟩ = w ⟨k + 1, hjm⟩ := by
            rw [tildeAut_smul_succ N 0 m h w k hjm]; dsimp only
            split_ifs <;> first | rfl | simp [hh1]
          have hRn : ¬ ((∀ r ∈ List.range k, (coordList N size α w).getD r 0 = size r) ∧
              (coordList N size α w).getD k 0 = size k + 2) :=
            fun hc ↦ hz ((h_eq_inr k hk_m .z).mp hc.2)
          have hR : (if (∀ r ∈ List.range k, (coordList N size α w).getD r 0 = size r) ∧
                (coordList N size α w).getD k 0 = size k + 2
              then (permAt (k + 1)).getD ((coordList N size α w).getD (k + 1) 0) 0
              else (coordList N size α w).getD (k + 1) 0) =
              (coordList N size α w).getD (k + 1) 0 := by
            split_ifs; rfl
          rw [hL, hR, hget (k + 1) hjm]
    · have hL : (tildeAut N 0 h • w) ⟨k + 1, hjm⟩ = w ⟨k + 1, hjm⟩ := by
        rw [tildeAut_smul_succ N 0 m h w k hjm]; dsimp only; split_ifs; rfl
      have hRn : ¬ ((∀ r ∈ List.range k, (coordList N size α w).getD r 0 = size r) ∧
          (coordList N size α w).getD k 0 = size k + targetOffset) :=
        fun hc ↦ hall (hall_iff.mp hc.1)
      have hR : (if (∀ r ∈ List.range k, (coordList N size α w).getD r 0 = size r) ∧
            (coordList N size α w).getD k 0 = size k + targetOffset
          then (permAt (k + 1)).getD ((coordList N size α w).getD (k + 1) 0) 0
          else (coordList N size α w).getD (k + 1) 0) =
          (coordList N size α w).getD (k + 1) 0 := by
        split_ifs; rfl
      rw [hL, hR, hget (k + 1) hjm]

/-! ### 4. $\mathrm{EFRF}^+$ and Recursive Presentability -/

private noncomputable def gammaGenPermList {G : Type*} [Group G] {n₀ : ℕ} (N : ResidualChain G)
    (size : ℕ → ℕ) (phiL : ℕ → Fin n₀ → List ℕ) (psiL : ℕ → AltLetter6 → List ℕ)
    (α : ∀ n, Alphabet N n ≃ Fin (size n + 5)) (m : ℕ)
    (idx : Fin (mGamma G N n₀)) : List ℕ :=
  match (gammaGenEquiv N n₀).symm idx with
  | Sum.inl (Sum.inl i) =>
    permListOfAction size (tildeListAction size (fun k ↦ phiL k i) 1) m
  | Sum.inl (Sum.inr σ) =>
    permListOfAction size (tildeListAction size (fun k ↦ psiL k σ) 2) m
  | Sum.inr τ =>
    permListOfAction size
      (bListAction (Equiv.Perm.encodeFinList ((α 0).permCongr
        (τ : Equiv.Perm (Alphabet N 0))))) m

private lemma computable_gammaGenPermList {G : Type*} [Group G] {n₀ : ℕ}
    (N : ResidualChain G) {size : ℕ → ℕ} {phiL : ℕ → Fin n₀ → List ℕ}
    {psiL : ℕ → AltLetter6 → List ℕ} (α : ∀ n, Alphabet N n ≃ Fin (size n + 5))
    (hsize_comp : Computable size)
    (hphiL_comp : Computable fun p : ℕ × Fin n₀ ↦ phiL p.1 p.2)
    (hpsiL_comp : Computable fun p : ℕ × AltLetter6 ↦ psiL p.1 p.2) :
    Computable (gammaGenPermList N size phiL psiL α) := by
  have hcoord : ∀ idx : Fin (mGamma G N n₀),
      Computable fun m ↦ gammaGenPermList N size phiL psiL α m idx := by
    intro idx
    dsimp only [gammaGenPermList]
    cases (gammaGenEquiv N n₀).symm idx with
    | inl a =>
      cases a with
      | inl i =>
        have hperm : Computable fun k ↦ phiL k i :=
          hphiL_comp.comp (Computable.id.pair (Computable.const i))
        exact computable_permListOfAction hsize_comp
          (computable_tildeListAction hsize_comp hperm 1)
      | inr σ =>
        have hperm : Computable fun k ↦ psiL k σ :=
          hpsiL_comp.comp (Computable.id.pair (Computable.const σ))
        exact computable_permListOfAction hsize_comp
          (computable_tildeListAction hsize_comp hperm 2)
    | inr τ =>
      exact computable_permListOfAction hsize_comp
        (primrec₂_bListAction.to_comp.comp (Computable.const _) Computable.id)
  exact (Primrec.vector_get'.to_comp.comp (Computable.vector_ofFn hcoord)).of_eq fun m ↦ by
    funext idx; simp

private lemma decodeFinList_gammaGenPermList {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (N : ResidualChain G) (size : ℕ → ℕ)
    (phiL : ℕ → Fin n₀ → List ℕ) (psiL : ℕ → AltLetter6 → List ℕ)
    (α : ∀ n, Alphabet N n ≃ Fin (size n + 5))
    (hphi_dec : ∀ n i, Equiv.Perm.decodeFinList (size n + 5) (phiL n i) =
      some ((α n).permCongr (phiAction N n (φG (FreeGroup.of i)) :
        Equiv.Perm (Alphabet N n))))
    (hpsi_dec : ∀ n σ, Equiv.Perm.decodeFinList (size n + 5) (psiL n σ) =
      some ((α n).permCongr (psiAction N n σ : Equiv.Perm (Alphabet N n))))
    (hα_inr : ∀ n (e : Extra5), (α n (Sum.inr e)).1 =
      size n + match e with | .x => 0 | .y => 1 | .z => 2 | .p => 3 | .q => 4)
    (m : ℕ) (idx : Fin (mGamma G N n₀)) :
    Equiv.Perm.decodeFinList ((List.range m).map fun k ↦ size k + 5).prod
        (gammaGenPermList N size phiL psiL α m idx) =
      some ((levelWordEquivFin N size α m).permCongr
        (SeqTreeAut.levelHom m (gammaGenHom φG N (FreeGroup.of idx)).1)) := by
  dsimp only [gammaGenPermList]
  cases hidx : (gammaGenEquiv N n₀).symm idx with
  | inl a =>
    cases a with
    | inl i =>
      have hidx' : idx = gammaGenEquiv N n₀ (Sum.inl (Sum.inl i)) :=
        (Equiv.symm_apply_eq _).mp hidx
      rw [hidx', gammaGenHom_of_left, coe_gammaEmbed]
      exact decodeFinList_permListOfAction N size α
        (tildeAut N 0 (φG (FreeGroup.of i), 1)) _
        (coordList_tildeAut N size α hα_inr (φG (FreeGroup.of i), 1)
          (fun k ↦ phiL k i) 1 (Or.inl ⟨rfl, rfl, fun k ↦ hphi_dec k i⟩)) m
    | inr σ =>
      have hidx' : idx = gammaGenEquiv N n₀ (Sum.inl (Sum.inr σ)) :=
        (Equiv.symm_apply_eq _).mp hidx
      rw [hidx', gammaGenHom_of_mid]
      exact decodeFinList_permListOfAction N size α (tildeAut N 0 (1, σ)) _
        (coordList_tildeAut N size α hα_inr (1, σ) (fun k ↦ psiL k σ) 2
          (Or.inr ⟨rfl, rfl, fun k ↦ hpsi_dec k σ⟩)) m
  | inr τ =>
    have hidx' : idx = gammaGenEquiv N n₀ (Sum.inr τ) := (Equiv.symm_apply_eq _).mp hidx
    rw [hidx', gammaGenHom_of_right]
    exact decodeFinList_permListOfAction N size α (bAut N 0 τ) _
      (coordList_bAut N size α τ) m

private def gammaSep (mΓ : ℕ) (sizesProd : ℕ → ℕ) (fΓ : ℕ → Fin mΓ → List ℕ)
    (w : FreeGroup (Fin mΓ)) : Option (ℕ × (Fin mΓ → List ℕ)) :=
  let m := 2 * w.toWord.length
  let k := sizesProd m
  if w.toWord.length = 0 ∨
      FreeGroup.evalPermList mΓ k (fΓ m) w = some (Equiv.Perm.idFinList k)
  then none
  else some (k, fΓ m)

private lemma computable_gammaSep (mΓ : ℕ) {sizesProd : ℕ → ℕ}
    {fΓ : ℕ → Fin mΓ → List ℕ} (hsizes : Computable sizesProd) (hfΓ : Computable fΓ) :
    Computable (gammaSep mΓ sizesProd fΓ) := by
  have hlen_comp : Computable fun w : FreeGroup (Fin mΓ) ↦ w.toWord.length :=
    (Computable.list_length.comp FreeGroup.primrec_primToWord.to_comp).of_eq fun w ↦ by simp
  have hm_comp : Computable fun w : FreeGroup (Fin mΓ) ↦ 2 * w.toWord.length :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) hlen_comp
  have hk_comp : Computable fun w : FreeGroup (Fin mΓ) ↦ sizesProd (2 * w.toWord.length) :=
    hsizes.comp hm_comp
  have hf_comp : Computable fun w : FreeGroup (Fin mΓ) ↦ fΓ (2 * w.toWord.length) :=
    hfΓ.comp hm_comp
  have heval_comp : Computable fun w : FreeGroup (Fin mΓ) ↦
      FreeGroup.evalPermList mΓ (sizesProd (2 * w.toWord.length))
        (fΓ (2 * w.toWord.length)) w :=
    (FreeGroup.computable_evalPermList mΓ).comp ((hk_comp.pair hf_comp).pair Computable.id)
  have hid_comp : Computable fun w : FreeGroup (Fin mΓ) ↦
      some (Equiv.Perm.idFinList (sizesProd (2 * w.toWord.length))) :=
    Computable.option_some.comp (Equiv.Perm.primrec_idFinList.to_comp.comp hk_comp)
  have hcond_comp : Computable fun w : FreeGroup (Fin mΓ) ↦
      decide (w.toWord.length = 0 ∨
        FreeGroup.evalPermList mΓ (sizesProd (2 * w.toWord.length))
          (fΓ (2 * w.toWord.length)) w =
          some (Equiv.Perm.idFinList (sizesProd (2 * w.toWord.length)))) :=
    (Primrec.or.to_comp.comp
      (hlen_comp.computablePred_eq (Computable.const 0)).decide
      (heval_comp.computablePred_eq hid_comp).decide).of_eq fun w ↦ by
        by_cases h1 : w.toWord.length = 0 <;>
          by_cases h2 : FreeGroup.evalPermList mΓ (sizesProd (2 * w.toWord.length))
            (fΓ (2 * w.toWord.length)) w =
            some (Equiv.Perm.idFinList (sizesProd (2 * w.toWord.length))) <;>
          simp [h1, h2]
  exact (Computable.cond hcond_comp (Computable.const none)
    (Computable.option_some.comp (hk_comp.pair hf_comp))).of_eq fun w ↦ by
      dsimp only [gammaSep]; simp [Bool.cond_eq_ite]

private lemma isEFRFPlus_and_isRecursivelyPresented_of_data {G : Type*} [Group G] {n₀ : ℕ}
    (φG : FreeGroup (Fin n₀) →* G) (hφG : Function.Surjective φG)
    (N : ResidualChain G) (size : ℕ → ℕ)
    (phiL : ℕ → Fin n₀ → List ℕ) (psiL : ℕ → AltLetter6 → List ℕ)
    (α : ∀ n, Alphabet N n ≃ Fin (size n + 5))
    (hsize_comp : Computable size)
    (hphiL_comp : Computable fun p : ℕ × Fin n₀ ↦ phiL p.1 p.2)
    (hpsiL_comp : Computable fun p : ℕ × AltLetter6 ↦ psiL p.1 p.2)
    (hN_len : ∀ n (w : FreeGroup (Fin n₀)), w.toWord.length ≤ n + 1 → φG w ∈ N.N n → φG w = 1)
    (hphi_dec : ∀ n i, Equiv.Perm.decodeFinList (size n + 5) (phiL n i) =
      some ((α n).permCongr (phiAction N n (φG (FreeGroup.of i)) :
        Equiv.Perm (Alphabet N n))))
    (hpsi_dec : ∀ n σ, Equiv.Perm.decodeFinList (size n + 5) (psiL n σ) =
      some ((α n).permCongr (psiAction N n σ : Equiv.Perm (Alphabet N n))))
    (hα_inr : ∀ n (e : Extra5), (α n (Sum.inr e)).1 =
      size n + match e with | .x => 0 | .y => 1 | .z => 2 | .p => 3 | .q => 4) :
    Group.IsEFRFPlus (Gamma N 0) ∧ Group.IsRecursivelyPresented (Gamma N 0) := by
  let mΓ := mGamma G N n₀
  let fΓ := gammaGenPermList N size phiL psiL α
  let sizesProd : ℕ → ℕ := fun m ↦ ((List.range m).map fun k ↦ size k + 5).prod
  let σGen : ∀ m, Fin mΓ → Equiv.Perm (Fin (sizesProd m)) := fun m idx ↦
    (levelWordEquivFin N size α m).permCongr
      (SeqTreeAut.levelHom m (gammaGenHom φG N (FreeGroup.of idx)).1)
  have hfΓ_comp : Computable fΓ :=
    computable_gammaGenPermList N α hsize_comp hphiL_comp hpsiL_comp
  have hsizesProd_comp : Computable sizesProd :=
    Computable.list_prod <| Computable.list_map Primrec.list_range.to_comp
      (Primrec.nat_add.to_comp.comp (hsize_comp.comp Computable.snd) (Computable.const 5)).to₂
  have hσGen_dec : ∀ m idx,
      Equiv.Perm.decodeFinList (sizesProd m) (fΓ m idx) = some (σGen m idx) := fun m idx ↦
    decodeFinList_gammaGenPermList φG N size phiL psiL α hphi_dec hpsi_dec hα_inr m idx
  have hlift_eq : ∀ (m : ℕ) (u : FreeGroup (Fin mΓ)),
      FreeGroup.lift (σGen m) u =
        (levelWordEquivFin N size α m).permCongr
          (SeqTreeAut.levelHom m (gammaGenHom φG N u).1) := fun m u ↦ by
    have hcomp : FreeGroup.lift (σGen m) =
        ((Equiv.permCongrHom (levelWordEquivFin N size α m)).toMonoidHom.comp
          ((SeqTreeAut.levelHom m).comp
            ((Gamma N 0).subtype.comp (gammaGenHom φG N)))) := by
      ext idx; rfl
    exact DFunLike.congr_fun hcomp u
  have hgammaSep_comp : Computable (gammaSep mΓ sizesProd fΓ) :=
    computable_gammaSep mΓ hsizesProd_comp hfΓ_comp
  have heval_iff : ∀ (m : ℕ) (u : FreeGroup (Fin mΓ)),
      FreeGroup.evalPermList mΓ (sizesProd m) (fΓ m) u =
          some (Equiv.Perm.idFinList (sizesProd m)) ↔
        SeqTreeAut.levelHom m (gammaGenHom φG N u).1 = 1 := fun m u ↦ by
    rw [FreeGroup.evalPermList_eq_some_idFinList_iff (hσGen_dec m) u, hlift_eq m u,
      ← Equiv.permCongrHom_coe, ← map_one (levelWordEquivFin N size α m).permCongrHom,
      (levelWordEquivFin N size α m).permCongrHom.injective.eq_iff]
  have hnone : ∀ w : FreeGroup (Fin mΓ),
      gammaSep mΓ sizesProd fΓ w = none ↔ gammaGenHom φG N w = 1 := fun w ↦ by
    dsimp only [gammaSep]
    split_ifs with hcond
    · simp only [true_iff]
      rcases hcond with hw0 | hlev
      · have hw1 : w = 1 := by
          rw [← FreeGroup.mk_toWord (x := w), List.length_eq_zero_iff.mp hw0]; rfl
        rw [hw1, map_one]
      · exact (gammaGenHom_eq_one_iff_levelHom_eq_one φG N hN_len w).mpr
          ((heval_iff _ _).mp hlev)
    · simp only [false_iff]
      intro hw1
      exact hcond (Or.inr ((heval_iff _ _).mpr
        ((gammaGenHom_eq_one_iff_levelHom_eq_one φG N hN_len w).mp hw1)))
  have hsep : ∀ w p, gammaSep mΓ sizesProd fΓ w = some p →
      Group.IsPermSeparator (gammaGenHom φG N) w p := by
    intro w p hp
    dsimp only [gammaSep] at hp
    split_ifs at hp with hcond
    cases hp
    refine Group.isPermSeparator_iff.mpr
      ⟨σGen (2 * w.toWord.length), hσGen_dec (2 * w.toWord.length), fun u hu ↦ ?_, ?_⟩
    · rw [MonoidHom.mem_ker, hlift_eq, MonoidHom.mem_ker.mp hu, Subgroup.coe_one, map_one,
        ← Equiv.permCongrHom_coe, map_one]
    · intro hlift1
      apply hcond
      exact Or.inr ((FreeGroup.evalPermList_eq_some_idFinList_iff
        (hσGen_dec (2 * w.toWord.length)) w).mpr hlift1)
  have hE_Gamma : Group.IsEFRFPlus (Gamma N 0) := by
    refine Group.isEFRFPlus_iff.mpr ⟨mΓ, gammaGenHom φG N, gammaGenHom_surjective φG hφG N,
      fun w ↦ Part.ofOption (gammaSep mΓ sizesProd fΓ w), hgammaSep_comp.ofOption,
      fun w ↦ ⟨?_, fun hw ↦ ?_⟩⟩
    · simp only [Part.ofOption_dom, Option.isSome_iff_ne_none, ne_eq, hnone w]
    · exact hsep w _ (Option.mem_def.mp (Part.mem_ofOption.mp (Part.get_mem hw)))
  have hR_Gamma : Group.IsRecursivelyPresented (Gamma N 0) := by
    rw [Group.isRecursivelyPresented_iff_rePred_ker (gammaGenHom_surjective φG hφG N)]
    exact ((hgammaSep_comp.computablePred_eq (Computable.const none)).to_re).of_eq fun w ↦ by
      rw [hnone w]; rfl
  exact ⟨hE_Gamma, hR_Gamma⟩

/-- **Proposition, $\mathrm{EFRF}^+$:** if `φG` is a finite
generating surjection onto `G` with computable permutation-separator `F`, then
`Gamma (computableChain φG hφG F hF_none hF_sep) 0` is `Group.IsEFRFPlus`. -/
theorem isEFRFPlus_Gamma_zero {G : Type*} [Group G] {n₀ : ℕ}
    {φG : FreeGroup (Fin n₀) →* G} (hφG : Function.Surjective φG)
    (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)))
    (hF_comp : Computable F)
    (hF_none : ∀ w, F w = none ↔ φG w = 1)
    (hF_sep : ∀ w p, F w = some p → Group.IsPermSeparator φG w p) :
    Group.IsEFRFPlus (Gamma (computableChain φG hφG F hF_none hF_sep) 0) :=
  (isEFRFPlus_and_isRecursivelyPresented_of_data φG hφG
    (computableChain φG hφG F hF_none hF_sep) (qSize F) (phiPermList F) (psiPermList F)
    (alphaEquiv φG hφG F hF_none hF_sep) (computable_qSize hF_comp)
    (computable_phiPermList hF_comp) (computable_psiPermList hF_comp)
    (fun _ _ hlen hmem ↦ wordLength_gt_of_mem_computableChain φG hφG F hF_none hF_sep hlen hmem)
    (decodeFinList_phiPermList φG hφG F hF_none hF_sep)
    (decodeFinList_psiPermList φG hφG F hF_none hF_sep)
    (alphaEquiv_inr_val φG hφG F hF_none hF_sep)).1

/-- **Proposition, recursive presentability:** if `φG` is a
finite generating surjection onto `G` with computable permutation-separator `F`, then
`Gamma (computableChain φG hφG F hF_none hF_sep) 0` is `Group.IsRecursivelyPresented`. -/
theorem isRecursivelyPresented_Gamma_zero {G : Type*} [Group G] {n₀ : ℕ}
    {φG : FreeGroup (Fin n₀) →* G} (hφG : Function.Surjective φG)
    (F : FreeGroup (Fin n₀) → Option (ℕ × (Fin n₀ → List ℕ)))
    (hF_comp : Computable F)
    (hF_none : ∀ w, F w = none ↔ φG w = 1)
    (hF_sep : ∀ w p, F w = some p → Group.IsPermSeparator φG w p) :
    Group.IsRecursivelyPresented (Gamma (computableChain φG hφG F hF_none hF_sep) 0) :=
  (isEFRFPlus_and_isRecursivelyPresented_of_data φG hφG
    (computableChain φG hφG F hF_none hF_sep) (qSize F) (phiPermList F) (psiPermList F)
    (alphaEquiv φG hφG F hF_none hF_sep) (computable_qSize hF_comp)
    (computable_phiPermList hF_comp) (computable_psiPermList hF_comp)
    (fun _ _ hlen hmem ↦ wordLength_gt_of_mem_computableChain φG hφG F hF_none hF_sep hlen hmem)
    (decodeFinList_phiPermList φG hφG F hF_none hF_sep)
    (decodeFinList_psiPermList φG hφG F hF_none hF_sep)
    (alphaEquiv_inr_val φG hφG F hF_none hF_sep)).2

/-- **Existence of computable branch group:** every recursively
presented $\mathrm{EFRF}^+$ group `G` embeds via a Frattini embedding into a finitely generated,
recursively presented, $\mathrm{EFRF}^+$ branch group `Gamma N 0`. -/
theorem exists_computable_branch_isEFRFPlus_isRecursivelyPresented {G : Type*} [Group G]
    (hE : Group.IsEFRFPlus G) (hR : Group.IsRecursivelyPresented G) :
    ∃ N : ResidualChain G,
      Group.IsEFRFPlus (Gamma N 0) ∧ Group.IsRecursivelyPresented (Gamma N 0) ∧
      Group.IsFrattiniEmbedding (gammaEmbed N 0) ∧ Group.FG (Gamma N 0) ∧
      Group.IsBranchGroup (Gamma N 0) := by
  have : Group.FG G := hE.fg
  obtain ⟨n₀, φG, hφG, _⟩ := Group.isEFRFPlus_iff.mp hE
  obtain ⟨N, size, phiL, psiL, α, hsize_comp, hphiL_comp, hpsiL_comp, _, hN_len,
    hphi_dec, hpsi_dec, hα_inr⟩ := exists_computable_chain_with_Y hE hR hφG
  obtain ⟨hE_Gamma, hR_Gamma⟩ := isEFRFPlus_and_isRecursivelyPresented_of_data φG hφG N size
    phiL psiL α hsize_comp hphiL_comp hpsiL_comp hN_len hphi_dec hpsi_dec hα_inr
  exact ⟨N, hE_Gamma, hR_Gamma, fratiniEmbedding_tildeAut N 0, fg_Gamma N 0,
    isBranchGroup_Gamma N 0⟩

end

end Papers.arxiv_2509_12161
