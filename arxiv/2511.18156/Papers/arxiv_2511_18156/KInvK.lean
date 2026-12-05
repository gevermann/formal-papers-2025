module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward E. Allen, Kyle Celano, Sarah K.
   Mason, "A new proof of an Eğecioğlu--Remmel inverse Kostka matrix problem via a
   Garsia--Milne involution involving Sym and NSym", arXiv:2511.18156v1,
   https://arxiv.org/abs/2511.18156v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18156.KKInv

/-!
# Common-Shape THC/IT Pairs and Transition Primitives for $\tilde{K}^{-1}\tilde{K} = I$

Formalizes `WeightedTHCITPair`, $C_{\alpha,\beta}$ (`pairSetKInvK`), diagonal uniqueness
(`pairSetKInvK_self_eq_singleton`), tail-fixed prefix split (`tailSplitK`), minimal-permutation row
selection (`minPermRow`), and the row-insertion (`step4*`), cell-shift (`step5a*`), and
row-deletion (`step5b*`) transitions for Section 4 of
`arXiv:2511.18156v1`.
-/

public section
namespace Papers.arxiv_2511_18156
open Finset

/-! ### Common-Shape Pair Carrier, `pairSetKInvK`, and Diagonal Uniqueness -/
section PairsAndSameComp
/-- Common-shape pair `(γ, (T, S))` of `T : THC γ` and `S : BoundedIT m γ` with `|γ| = n`. -/
abbrev WeightedTHCITPair (n m : ℕ) : Type :=
  Σ γ : {γ : List ℕ+ // γ ∈ NSym.compsOfWeight n}, THC γ.1 × BoundedIT m γ.1
/-- Decidable equality on `WeightedTHCITPair n m`. -/
instance instDecidableEqWeightedTHCITPair (n m : ℕ) : DecidableEq (WeightedTHCITPair n m) :=
  inferInstance
/-- Finite enumeration of `WeightedTHCITPair n m`. -/
noncomputable instance instFintypeWeightedTHCITPair (n m : ℕ) :
    Fintype (WeightedTHCITPair n m) := inferInstance
theorem weightedPair_ext {n m : ℕ} {p₁ p₂ : WeightedTHCITPair n m} (hγ : p₁.1.1 = p₂.1.1)
    (hperm : ∀ (i₁ : Fin p₁.1.1.length) (i₂ : Fin p₂.1.1.length),
      i₁.1 = i₂.1 → (p₁.2.1.perm i₁ : ℕ) = (p₂.2.1.perm i₂ : ℕ))
    (htab : ∀ (i₁ : Fin p₁.1.1.length) (j : Fin p₁.1.1[i₁].val),
      p₁.2.2.1 i₁.1 j.1 = p₂.2.2.1 i₁.1 j.1) : p₁ = p₂ := by
  rcases p₁ with ⟨⟨γ₁, _⟩, T₁, S₁⟩; rcases p₂ with ⟨⟨γ₂, _⟩, T₂, S₂⟩; dsimp at hγ; subst hγ
  refine Sigma.ext rfl (heq_of_eq (Prod.ext
    ((thcEquivPerm _).injective (Equiv.Perm.ext fun i ↦ Fin.ext (hperm i i rfl)))
    (Subtype.ext (ImmaculateTableau.ext_apply fun i j ↦ ?_))))
  by_cases hij : (i, j) ∈ compDiagramList γ₁
  · rcases mem_compDiagramList.mp hij with ⟨hi, hj⟩; exact htab ⟨i, hi⟩ ⟨j, hj⟩
  · exact (S₁.1.zeros hij).trans (S₂.1.zeros hij).symm
/-- Finite set $C_{\alpha,\beta}$ of common-shape pairs in `thcSet α γ × itFinset γ β`. -/
noncomputable def pairSetKInvK (α β : List ℕ+) :
    Finset (WeightedTHCITPair (NSym.compWeight α) β.length) := by
  classical exact Finset.univ.filter fun p ↦ p.2.1 ∈ thcSet α p.1.1 ∧ p.2.2 ∈ itFinset p.1.1 β
@[simp] theorem mem_pairSetKInvK {α β : List ℕ+}
    {p : WeightedTHCITPair (NSym.compWeight α) β.length} :
    p ∈ pairSetKInvK α β ↔ p.2.1 ∈ thcSet α p.1.1 ∧ p.2.2 ∈ itFinset p.1.1 β := by
  classical simp [pairSetKInvK]
/-- Factorization of the signed sum over $C_{\alpha,\beta}$ via `thcSet` and `itCard`. -/
theorem sum_sgn_pairSetKInvK_eq (α β : List ℕ+) :
    ∑ p ∈ pairSetKInvK α β, (p.2.1.sgn : ℤ) = ∑ γ ∈ NSym.compsOfWeight (NSym.compWeight α),
      (∑ T ∈ thcSet α γ, (T.sgn : ℤ)) * (itCard γ β : ℤ) := by
  classical rw [← Finset.sum_fiberwise_of_maps_to fun p (_ : p ∈ pairSetKInvK α β) ↦ p.1.2]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  have hfib : ∑ p ∈ (pairSetKInvK α β).filter (fun p ↦ p.1.1 = γ), (p.2.1.sgn : ℤ) =
      ∑ x ∈ thcSet α γ ×ˢ itFinset γ β, (x.1.sgn : ℤ) := by
    refine Finset.sum_bij' (fun p hp ↦ (cast (congrArg THC (mem_filter.mp hp).2) p.2.1,
        cast (congrArg (BoundedIT β.length) (mem_filter.mp hp).2) p.2.2))
      (fun x _ ↦ ⟨⟨γ, hγ⟩, x.1, x.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl) ?_
    · rintro ⟨⟨γ', _⟩, T, S⟩ hp; rcases mem_filter.mp hp with ⟨hpC, hpg⟩
      dsimp at hpg; subst hpg; exact mem_product.mpr (mem_pairSetKInvK.mp hpC)
    · intro x hx; exact mem_filter.mpr ⟨mem_pairSetKInvK.mpr (mem_product.mp hx), rfl⟩
    · rintro ⟨⟨γ', _⟩, T, S⟩ hp; have hpg : γ' = γ := (mem_filter.mp hp).2; subst hpg; rfl
    · rintro ⟨⟨γ', _⟩, T, S⟩ hp; have hpg : γ' = γ := (mem_filter.mp hp).2; subst hpg; rfl
  rw [hfib, Finset.sum_product, Finset.sum_mul]; refine Finset.sum_congr rfl fun T _ ↦ ?_
  dsimp only; rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
/-- Diagonal uniqueness on `pairSetKInvK α α`. -/
theorem pairSetKInvK_self_eq_singleton (α : List ℕ+) :
    pairSetKInvK α α = {⟨⟨α, NSym.mem_compsOfWeight_iff.mpr rfl⟩,
      (permToTHC _ 1 : THC α), highestWeightBoundedIT α⟩} := by
  rw [Finset.eq_singleton_iff_unique_mem]
  refine ⟨mem_pairSetKInvK.mpr ⟨by rw [thc_self_unique α, mem_singleton],
    by rw [itFinset_self_eq_singleton α, mem_singleton]⟩, fun p hp ↦ ?_⟩
  rcases p with ⟨⟨γ, hγ⟩, T, S⟩; rcases mem_pairSetKInvK.mp hp with ⟨hT, hS⟩
  obtain rfl : α = γ := compLexGe_antisymm (dom_lem_thc ⟨T, hT⟩) (dom_lem_IT ⟨S, hS⟩)
  obtain rfl := (thc_self_unique α ▸ mem_singleton).mp hT
  obtain rfl := (itFinset_self_eq_singleton α ▸ mem_singleton).mp hS; rfl
theorem sum_sgn_pairSetKInvK_self (α : List ℕ+) :
    ∑ p ∈ pairSetKInvK α α, (p.2.1.sgn : ℤ) = 1 := by
  rw [pairSetKInvK_self_eq_singleton α, Finset.sum_singleton, sgn_permToTHC_one]; rfl
end PairsAndSameComp

/-! ### Tail-Fixed Split, Row Selection, and Structural Helpers -/
section TailSplitAndHelpers
/-- Tail-fixed condition at prefix split `k` for `(T, S)`. -/
@[expose] def IsTailFixed {γ : List ℕ+} {m : ℕ} (T : THC γ) (S : BoundedIT m γ) (k : ℕ) : Prop :=
  ∀ i : Fin γ.length, k ≤ i.1 → (T.perm i : ℕ) = i.1 ∧
    (∀ j : Fin γ[i].val, S.1 i.1 j.1 = m - γ.length + i.1) ∧
    (∀ i' : Fin γ.length, i' ≠ i → ∀ j : Fin γ[i'].val, S.1 i'.1 j.1 ≠ m - γ.length + i.1)
/-- Decidability of `IsTailFixed T S k`. -/
instance instDecidableIsTailFixed {γ : List ℕ+} {m : ℕ} (T : THC γ) (S : BoundedIT m γ) (k : ℕ) :
    Decidable (IsTailFixed T S k) := inferInstanceAs (Decidable (∀ i : Fin γ.length, k ≤ i.1 → _))
theorem exists_isTailFixed {γ : List ℕ+} {m : ℕ} (T : THC γ) (S : BoundedIT m γ) :
    ∃ k, IsTailFixed T S k := ⟨γ.length, fun i hi ↦ absurd hi (not_le_of_gt i.2)⟩
/-- Smallest `k ≤ γ.length` satisfying `IsTailFixed T S k`. -/
def tailSplitK {γ : List ℕ+} {m : ℕ} (T : THC γ) (S : BoundedIT m γ) : ℕ :=
  Nat.find (exists_isTailFixed T S)
theorem tailSplitK_le {γ : List ℕ+} {m : ℕ} (T : THC γ) (S : BoundedIT m γ) :
    tailSplitK T S ≤ γ.length :=
  Nat.find_min' (exists_isTailFixed T S) fun i hi ↦ absurd hi (not_le_of_gt i.2)
theorem isTailFixed_tailSplitK {γ : List ℕ+} {m : ℕ} (T : THC γ) (S : BoundedIT m γ) :
    IsTailFixed T S (tailSplitK T S) := Nat.find_spec (exists_isTailFixed T S)
theorem not_isTailFixed_pred {γ : List ℕ+} {m : ℕ} (T : THC γ) (S : BoundedIT m γ)
    (hk : 0 < tailSplitK T S) : ¬ IsTailFixed T S (tailSplitK T S - 1) :=
  Nat.find_min (exists_isTailFixed T S) (Nat.sub_lt hk Nat.one_pos)
theorem tailSplitK_eq_of_spec {γ : List ℕ+} {m : ℕ} (T : THC γ) (S : BoundedIT m γ) {k : ℕ}
    (hfix : IsTailFixed T S k) (hpred : 0 < k → ¬ IsTailFixed T S (k - 1)) :
    tailSplitK T S = k := by
  refine le_antisymm (Nat.find_min' (exists_isTailFixed T S) hfix) ?_
  rcases Nat.eq_zero_or_pos k with rfl | hkpos; · exact Nat.zero_le _
  by_contra hlt; exact hpred hkpos fun i hi ↦
    isTailFixed_tailSplitK T S i ((Nat.le_pred_of_lt (not_le.mp hlt)).trans hi)
theorem tailSplitK_eq_zero_iff {γ : List ℕ+} {m : ℕ} {T : THC γ} {S : BoundedIT m γ}
    (hδ : ∀ i : Fin γ.length, 0 ≤ T.delta i) (hSpos : ∀ c : Fin m, 0 < S.1.content c) :
    tailSplitK T S = 0 ↔
      T.content = List.ofFn fun c : Fin m ↦ Nat.toPNat (S.1.content c) (hSpos c) := by
  let β : List ℕ+ := List.ofFn fun c : Fin m ↦ Nat.toPNat (S.1.content c) (hSpos c); constructor
  · intro hk0; have hfix : IsTailFixed T S 0 := hk0 ▸ isTailFixed_tailSplitK T S
    have hperm : T.perm = 1 := Equiv.Perm.ext fun i ↦ Fin.ext (hfix i (Nat.zero_le _)).1
    have hm_le : γ.length ≤ m := length_le_of_boundedIT S
    have hm_eq : γ.length = m := by
      by_contra hne; obtain ⟨⟨i, j⟩, hij⟩ := Finset.card_pos.mp
        (ImmaculateTableau.content_apply S.1 0 ▸ hSpos ⟨0, by omega⟩)
      rcases mem_filter.mp hij with ⟨hc, h0⟩; rcases mem_compDiagramList.mp hc with ⟨hi, hj⟩
      have hval := (hfix ⟨i, hi⟩ (Nat.zero_le _)).2.1 ⟨j, hj⟩; dsimp at hval h0; omega
    have hSeq : S.1 = ImmaculateTableau.highestWeightIT γ :=
      ImmaculateTableau.ext_apply fun a b ↦ by
      by_cases hab : (a, b) ∈ compDiagramList γ
      · rcases mem_compDiagramList.mp hab with ⟨ha, hb⟩
        have hval := (hfix ⟨a, ha⟩ (Nat.zero_le _)).2.1 ⟨b, hb⟩
        rw [ImmaculateTableau.highestWeightIT_apply, ite_eq_left hab]; dsimp at hval; omega
      · rw [S.1.zeros hab, ImmaculateTableau.highestWeightIT_apply, ite_eq_right hab]
    rw [(content_eq_shape_iff_perm_eq_one T).mpr hperm]
    refine List.ext_getElem (by simp [hm_eq]) fun c hc1 _ ↦ PNat.eq ?_
    have hcnt := ImmaculateTableau.content_highestWeightIT γ c
    rw [← hSeq, List.getD_eq_getElem _ _ (by simpa using hc1), List.getElem_map] at hcnt
    rw [List.getElem_ofFn]; exact hcnt.symm
  · intro hTc; let S' : BoundedIT β.length γ := ⟨S.1, fun i j hij ↦ by simpa [β] using S.2 i j hij⟩
    have hS' : S' ∈ itFinset γ β := mem_itFinset.mpr fun c ↦ by simp [S', β]; rfl
    have hγβ : γ = β := compLexGe_antisymm (dom_lem_IT ⟨S', hS'⟩)
      (dom_lem_thc ⟨T, (mem_thcSet_iff β γ T).mpr ⟨hδ, hTc⟩⟩)
    have hm_eq : γ.length = m := by have := congrArg List.length hγβ; simpa [β] using this
    have hTeq : T = (permToTHC _ 1 : THC γ) :=
      (thc_self_unique γ ▸ mem_singleton).mp ((mem_thcSet_iff γ γ T).mpr ⟨hδ, hTc.trans hγβ.symm⟩)
    let S'' : BoundedIT γ.length γ := ⟨S.1, fun a b hab ↦ hm_eq.symm ▸ S.2 a b hab⟩
    have hS'' : S'' ∈ itFinset γ γ := mem_itFinset.mpr fun c ↦ by
      have hcβ : (γ[c] : ℕ+) = β[c.1]'(by simp [β, ← hm_eq]) := by simp [Fin.getElem_fin, hγβ]
      rw [hcβ]; simp [S'', β]; rfl
    have hS1 : S.1 = ImmaculateTableau.highestWeightIT γ :=
      congrArg Subtype.val ((itFinset_self_eq_singleton γ ▸ mem_singleton).mp hS'')
    rw [tailSplitK]; refine Nat.le_zero.mp (Nat.find_min' (exists_isTailFixed T S) fun i _ ↦
      ⟨by rw [hTeq, perm_permToTHC]; rfl, fun j ↦ by
         have hm : (i.1, j.1) ∈ compDiagramList γ := mem_compDiagramList.mpr ⟨i.2, j.2⟩
         rw [hS1, ImmaculateTableau.highestWeightIT_apply, ite_eq_left hm, ← hm_eq]; omega,
       fun i' hi' j ↦ by
         have hm : (i'.1, j.1) ∈ compDiagramList γ := mem_compDiagramList.mpr ⟨i'.2, j.2⟩
         rw [hS1, ImmaculateTableau.highestWeightIT_apply, ite_eq_left hm, ← hm_eq]
         exact fun h ↦ hi' (Fin.ext (by omega))⟩)
theorem tailSplitK_eq_zero_iff_mem {α β : List ℕ+}
    {p : WeightedTHCITPair (NSym.compWeight α) β.length} (hp : p ∈ pairSetKInvK α β) :
    tailSplitK p.2.1 p.2.2 = 0 ↔ α = β := by
  rcases mem_pairSetKInvK.mp hp with ⟨hT, hS⟩
  rcases (mem_thcSet_iff α p.1.1 p.2.1).mp hT with ⟨hδ, hTc⟩
  have hSpos (c : Fin β.length) : 0 < p.2.2.1.content c := (mem_itFinset.mp hS c) ▸ β[c].pos
  rw [tailSplitK_eq_zero_iff hδ hSpos, hTc, show (List.ofFn fun c : Fin β.length ↦
    Nat.toPNat (p.2.2.1.content c) (hSpos c)) = β from List.ext_getElem (by simp) fun i hi _ ↦
      PNat.eq (by rw [List.getElem_ofFn]; exact mem_itFinset.mp hS ⟨i, by simpa using hi⟩)]
/-- Rows of `S` containing entry `v`. -/
def rowsContaining {γ : List ℕ+} {m : ℕ} (S : BoundedIT m γ) (v : ℕ) : Finset (Fin γ.length) :=
  Finset.univ.filter fun i : Fin γ.length ↦ ∃ j : Fin γ[i].val, S.1 i.1 j.1 = v
@[simp] theorem mem_rowsContaining {γ : List ℕ+} {m : ℕ} {S : BoundedIT m γ} {v : ℕ}
    {i : Fin γ.length} : i ∈ rowsContaining S v ↔ ∃ j : Fin γ[i].val, S.1 i.1 j.1 = v := by
  simp [rowsContaining]
/-- Row `r` in `rowsContaining S (m - γ.length + (tailSplitK T S - 1))` minimizing `T.perm r`. -/
def minPermRow {γ : List ℕ+} {m : ℕ} (T : THC γ) (S : BoundedIT m γ)
    (hSpos : ∀ c : Fin m, 0 < S.1.content c) (hk : 0 < tailSplitK T S) : Fin γ.length :=
  let v := m - γ.length + (tailSplitK T S - 1)
  T.perm.symm (((rowsContaining S v).image T.perm).min' (by
    have hm := length_le_of_boundedIT S; have hk_le := tailSplitK_le T S
    obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp
      (ImmaculateTableau.content_apply S.1 v ▸ hSpos ⟨v, by dsimp [v]; omega⟩)
    rcases mem_filter.mp hab with ⟨hc, hv⟩; rcases mem_compDiagramList.mp hc with ⟨ha, hb⟩
    exact Nonempty.image ⟨⟨a, ha⟩, mem_rowsContaining.mpr ⟨⟨b, hb⟩, hv⟩⟩ _))
theorem entry_le_target_of_lt_tailSplitK {γ : List ℕ+} {m : ℕ} {T : THC γ} {S : BoundedIT m γ}
    {i j : ℕ} (hi : i < tailSplitK T S) (hj : (i, j) ∈ compDiagramList γ) :
    S.1 i j ≤ m - γ.length + (tailSplitK T S - 1) := by
  by_contra hgt; push Not at hgt
  have hm := length_le_of_boundedIT S; have hk_le := tailSplitK_le T S; have hbd := S.2 i j hj
  let t := S.1 i j - (m - γ.length); have ht_lt : t < γ.length := by dsimp [t]; omega
  exact (isTailFixed_tailSplitK T S ⟨t, ht_lt⟩ (by dsimp [t]; omega)).2.2
    ⟨i, (mem_compDiagramList.mp hj).1⟩ (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    ⟨j, (mem_compDiagramList.mp hj).2⟩ (by dsimp [t]; omega)
theorem row_lt_of_mem_rowsContaining {γ : List ℕ+} {m : ℕ} {T : THC γ} {S : BoundedIT m γ}
    (hk : 0 < tailSplitK T S) {i : Fin γ.length}
    (hi : i ∈ rowsContaining S (m - γ.length + (tailSplitK T S - 1))) : i.1 < tailSplitK T S := by
  by_contra hge; rcases mem_rowsContaining.mp hi with ⟨j, hv⟩
  have := (isTailFixed_tailSplitK T S i (not_lt.mp hge)).2.1 j; omega
theorem perm_lt_of_mem_rowsContaining {γ : List ℕ+} {m : ℕ} {T : THC γ} {S : BoundedIT m γ}
    (hk : 0 < tailSplitK T S) {i : Fin γ.length}
    (hi : i ∈ rowsContaining S (m - γ.length + (tailSplitK T S - 1))) :
    (T.perm i : ℕ) < tailSplitK T S := by
  by_contra hge; have hfix := isTailFixed_tailSplitK T S (T.perm i) (not_lt.mp hge)
  have hinj := congrArg Fin.val (T.perm.injective (Fin.ext hfix.1))
  have hrow := row_lt_of_mem_rowsContaining hk hi; dsimp at hinj; omega
theorem last_entry_eq_of_mem_rowsContaining {γ : List ℕ+} {m : ℕ} {T : THC γ} {S : BoundedIT m γ}
    (hk : 0 < tailSplitK T S) {i : Fin γ.length}
    (hi : i ∈ rowsContaining S (m - γ.length + (tailSplitK T S - 1))) :
    S.1 i.1 (γ[i].val - 1) = m - γ.length + (tailSplitK T S - 1) := by
  rcases mem_rowsContaining.mp hi with ⟨j, hv⟩
  have hmem : (i.1, γ[i].val - 1) ∈ compDiagramList γ :=
    mem_compDiagramList.mpr ⟨i.2, Nat.sub_lt γ[i].pos Nat.one_pos⟩
  have hle := S.1.row_weak_of_le (Nat.le_pred_of_lt j.2) hmem
  have hup := entry_le_target_of_lt_tailSplitK (row_lt_of_mem_rowsContaining hk hi) hmem
  change S.1 i.1 j.1 ≤ S.1 i.1 (γ[i].val - 1) at hle; omega
theorem minPermRow_mem {γ : List ℕ+} {m : ℕ} (T : THC γ) (S : BoundedIT m γ)
    (hSpos : ∀ c : Fin m, 0 < S.1.content c) (hk : 0 < tailSplitK T S) :
    minPermRow T S hSpos hk ∈ rowsContaining S (m - γ.length + (tailSplitK T S - 1)) := by
  dsimp [minPermRow]; set s := (rowsContaining S (m - γ.length + (tailSplitK T S - 1))).image T.perm
  rcases mem_image.mp (Finset.min'_mem s _) with ⟨i, hi, hq⟩; rwa [← hq, Equiv.symm_apply_apply]
theorem perm_minPermRow_le {γ : List ℕ+} {m : ℕ} {T : THC γ} {S : BoundedIT m γ}
    {hSpos : ∀ c : Fin m, 0 < S.1.content c} {hk : 0 < tailSplitK T S} {i : Fin γ.length}
    (hi : i ∈ rowsContaining S (m - γ.length + (tailSplitK T S - 1))) :
    T.perm (minPermRow T S hSpos hk) ≤ T.perm i := by
  rw [minPermRow, Equiv.apply_symm_apply]; exact Finset.min'_le _ _ (mem_image_of_mem _ hi)
theorem minPermRow_eq_of_mem {γ : List ℕ+} {m : ℕ} {T : THC γ} {S : BoundedIT m γ}
    {hSpos : ∀ c : Fin m, 0 < S.1.content c} {hk : 0 < tailSplitK T S} {r₀ : Fin γ.length}
    (hr₀ : r₀ ∈ rowsContaining S (m - γ.length + (tailSplitK T S - 1)))
    (hmin : ∀ i ∈ rowsContaining S (m - γ.length + (tailSplitK T S - 1)), T.perm r₀ ≤ T.perm i) :
    minPermRow T S hSpos hk = r₀ :=
  T.perm.injective (le_antisymm (perm_minPermRow_le hr₀) (hmin _ (minPermRow_mem T S hSpos hk)))
theorem unique_of_perm_minPermRow_eq {γ : List ℕ+} {m : ℕ} {T : THC γ} {S : BoundedIT m γ}
    {hSpos : ∀ c : Fin m, 0 < S.1.content c} {hk : 0 < tailSplitK T S}
    (hq : (T.perm (minPermRow T S hSpos hk) : ℕ) = tailSplitK T S - 1)
    {i : Fin γ.length} (hi : i ∈ rowsContaining S (m - γ.length + (tailSplitK T S - 1))) :
    i = minPermRow T S hSpos hk := by
  have hle := perm_lt_of_mem_rowsContaining hk hi
  have hge := Fin.le_def.mp (perm_minPermRow_le (hSpos := hSpos) (hk := hk) hi)
  exact T.perm.injective (Fin.ext (by omega))
theorem step4_row_ge_two_and_col0_lt {γ : List ℕ+} {m : ℕ} {T : THC γ} {S : BoundedIT m γ}
    (hSpos : ∀ c : Fin m, 0 < S.1.content c) (hk : 0 < tailSplitK T S)
    (hq : (T.perm (minPermRow T S hSpos hk) : ℕ) = tailSplitK T S - 1) :
    2 ≤ γ[minPermRow T S hSpos hk].val ∧
      S.1 (tailSplitK T S - 1) 0 < m - γ.length + (tailSplitK T S - 1) := by
  have hm := length_le_of_boundedIT S; have hk_le := tailSplitK_le T S
  have hr_mem := minPermRow_mem T S hSpos hk; have hr_lt := row_lt_of_mem_rowsContaining hk hr_mem
  have hlast := last_entry_eq_of_mem_rowsContaining hk hr_mem
  have hk₁ : tailSplitK T S - 1 < γ.length := by omega
  have hcol0 : S.1 (tailSplitK T S - 1) 0 < m - γ.length + (tailSplitK T S - 1) := by
    refine lt_of_le_of_ne (entry_le_target_of_lt_tailSplitK (T := T) (S := S) (by omega)
      (firstCol_mem_compDiagramList hk₁)) fun heq ↦ ?_
    have hrk : (⟨tailSplitK T S - 1, hk₁⟩ : Fin γ.length) = minPermRow T S hSpos hk :=
      unique_of_perm_minPermRow_eq hq (mem_rowsContaining.mpr ⟨⟨0, γ[tailSplitK T S - 1].pos⟩, heq⟩)
    refine not_isTailFixed_pred T S hk fun i hi ↦ ?_
    rcases eq_or_lt_of_le hi with heqi | hlti
    · have hik : i = ⟨tailSplitK T S - 1, hk₁⟩ := Fin.ext heqi.symm; subst hik
      refine ⟨by simpa [← hrk] using hq, fun j ↦ ?_, fun i' hi' j hv ↦
        hi' ((unique_of_perm_minPermRow_eq hq (mem_rowsContaining.mpr ⟨j, hv⟩)).trans hrk.symm)⟩
      have h1 := S.1.row_weak_of_le (Nat.zero_le j.1) (mem_compDiagramList.mpr ⟨hk₁, j.2⟩)
      have h2 := entry_le_target_of_lt_tailSplitK (T := T) (S := S)
        (i := tailSplitK T S - 1) (j := j.1) (by omega) (mem_compDiagramList.mpr ⟨hk₁, j.2⟩)
      change S.1 (tailSplitK T S - 1) 0 ≤ S.1 (tailSplitK T S - 1) j.1 at h1; dsimp at *; omega
    · exact isTailFixed_tailSplitK T S i (by omega)
  refine ⟨?_, hcol0⟩; by_contra hlt2; have hpos := γ[minPermRow T S hSpos hk].pos
  rw [show γ[minPermRow T S hSpos hk].val = 1 by omega, Nat.sub_self] at hlast
  rcases eq_or_lt_of_le (show (minPermRow T S hSpos hk).1 ≤ tailSplitK T S - 1 by omega)
    with hrk | hlt
  · rw [hrk] at hlast; omega
  · have hfc := S.1.firstCol_strict hlt (firstCol_mem_compDiagramList hk₁); omega
theorem step5b_row_eq_and_perm_eq {γ : List ℕ+} {m : ℕ} {T : THC γ} {S : BoundedIT m γ}
    (hδ : ∀ i : Fin γ.length, 0 ≤ T.delta i) (hSpos : ∀ c : Fin m, 0 < S.1.content c)
    (hk : 0 < tailSplitK T S) (hq : (T.perm (minPermRow T S hSpos hk) : ℕ) ≠ tailSplitK T S - 1)
    (hlen1 : γ[minPermRow T S hSpos hk].val = 1) :
    (minPermRow T S hSpos hk).1 = tailSplitK T S - 1 ∧
      (T.perm (minPermRow T S hSpos hk) : ℕ) = tailSplitK T S - 2 ∧ 2 ≤ tailSplitK T S := by
  have hm := length_le_of_boundedIT S; have hk_le := tailSplitK_le T S
  have hr_mem := minPermRow_mem T S hSpos hk; have hr_lt := row_lt_of_mem_rowsContaining hk hr_mem
  have hlast := last_entry_eq_of_mem_rowsContaining hk hr_mem
  have hq_lt := perm_lt_of_mem_rowsContaining hk hr_mem; rw [hlen1, Nat.sub_self] at hlast
  have hr_eq : (minPermRow T S hSpos hk).1 = tailSplitK T S - 1 := by
    by_contra hne; have hlt : (minPermRow T S hSpos hk).1 < tailSplitK T S - 1 := by omega
    have hk₁ : tailSplitK T S - 1 < γ.length := by omega
    have hfc := S.1.firstCol_strict hlt (firstCol_mem_compDiagramList hk₁)
    have hle := entry_le_target_of_lt_tailSplitK (T := T) (S := S) (by omega)
      (firstCol_mem_compDiagramList hk₁); omega
  have hδr := hδ (minPermRow T S hSpos hk); rw [T.delta_eq, hlen1, hr_eq] at hδr
  exact ⟨hr_eq, by omega, by omega⟩
end TailSplitAndHelpers

/-! ### Permutation, Summation, and Tableau-Row Helpers -/
section PermAndListHelpers
/-- Embed `σ : Equiv.Perm (Fin m)` into `Equiv.Perm (Fin (m + 1))` fixing `Fin.last m`. -/
def extendPerm1 {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun i := if h : i.1 < m then (σ ⟨i.1, h⟩).castSucc else Fin.last m
  invFun i := if h : i.1 < m then (σ.symm ⟨i.1, h⟩).castSucc else Fin.last m
  left_inv i := by
    by_cases h : i.1 < m <;> [simp [Fin.val_castSucc, h]; exact Fin.ext (by simp [h]; omega)]
  right_inv i := by
    by_cases h : i.1 < m <;> [simp [Fin.val_castSucc, h]; exact Fin.ext (by simp [h]; omega)]
private lemma extendPerm1_apply_lt {m : ℕ} (σ : Equiv.Perm (Fin m)) {i : Fin (m + 1)}
    (hi : i.1 < m) : (extendPerm1 σ i : ℕ) = (σ ⟨i.1, hi⟩ : ℕ) := by simp [extendPerm1, hi]
private lemma extendPerm1_sign {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (extendPerm1 σ).sign = σ.sign := by
  have heq : extendPerm1 σ = σ.viaFintypeEmbedding Fin.castSuccEmb := by
    ext i; by_cases h : i.1 < m
    · rw [show i = Fin.castSuccEmb ⟨i.1, h⟩ from Fin.ext rfl,
        Equiv.Perm.viaFintypeEmbedding_apply_image]; simp [extendPerm1, h]
    · have hnot : i ∉ Set.range (Fin.castSuccEmb : Fin m ↪ Fin (m + 1)) := by
        rintro ⟨j, hj⟩; exact h ((congrArg Fin.val hj) ▸ j.2)
      rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hnot]; simp [extendPerm1, h]; omega
  rw [heq, Equiv.Perm.viaFintypeEmbedding_sign]
/-- Restrict `σ : Equiv.Perm (Fin (m + 1))` fixing `Fin.last m` to `Equiv.Perm (Fin m)`. -/
def restrictPermLast {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (hlast : σ (Fin.last m) = Fin.last m) : Equiv.Perm (Fin m) where
  toFun i := ⟨(σ i.castSucc : ℕ), Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ _).2)
    fun heq ↦ (Fin.castSucc_ne_last i) (σ.injective (Fin.ext (by simpa [hlast] using heq)))⟩
  invFun i := ⟨(σ.symm i.castSucc : ℕ), Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ.symm _).2)
    fun heq ↦ (Fin.castSucc_ne_last i) (σ.symm.injective (Fin.ext (by
      have hs : σ.symm (Fin.last m) = Fin.last m := (Equiv.symm_apply_eq σ).mpr hlast.symm
      simpa [hs] using heq)))⟩
  left_inv i := Fin.ext (by simp)
  right_inv i := Fin.ext (by simp)
@[simp] theorem restrictPermLast_apply_val {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (hlast : σ (Fin.last m) = Fin.last m) (i : Fin m) :
    (restrictPermLast σ hlast i : ℕ) = (σ i.castSucc : ℕ) := by rfl
theorem restrictPermLast_sign {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (hlast : σ (Fin.last m) = Fin.last m) : (restrictPermLast σ hlast).sign = σ.sign := by
  have heq : extendPerm1 (restrictPermLast σ hlast) = σ := by
    ext i; by_cases h : i.1 < m
    · simp [extendPerm1, restrictPermLast, h]
    · have hi : i = Fin.last m := Fin.ext (by simp; omega); subst hi; simp [extendPerm1, hlast]
  rw [← extendPerm1_sign, heq]
private lemma flattenIntSeq_eq_of_insert_zero {m₁ m₂ : ℕ} (hm : m₁ = m₂ + 1) (v : Fin m₁ → ℤ)
    (w : Fin m₂ → ℤ) (k : ℕ) (hk : k ≤ m₂) (hk0 : v ⟨k, hm ▸ Nat.lt_succ_of_le hk⟩ = 0)
    (hlt : ∀ i : Fin m₂, i.1 < k → v ⟨i.1, hm ▸ Nat.lt_succ_of_lt i.2⟩ = w i)
    (hge : ∀ i : Fin m₂, k ≤ i.1 → v ⟨i.1 + 1, hm ▸ Nat.succ_lt_succ i.2⟩ = w i) :
    NSym.flattenIntSeq v = NSym.flattenIntSeq w := by
  subst hm; have heq : List.ofFn v = (List.ofFn w).take k ++ 0 :: (List.ofFn w).drop k := by
    refine List.ext_getElem (by simp [Nat.min_eq_left hk]; omega) fun i hi1 _ ↦ ?_
    have hi : i < m₂ + 1 := by simpa using hi1
    rw [List.getElem_ofFn]; rcases lt_trichotomy i k with hil | rfl | hig
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_ofFn]
      exact hlt ⟨i, hil.trans_le hk⟩ hil
    · rw [List.getElem_append_right (by simp [hk])]; simp [Nat.min_eq_left hk, hk0]
    · rw [List.getElem_append_right (by simp [Nat.min_eq_left hk]; omega)]
      rcases Nat.exists_eq_add_of_lt hig with ⟨d, rfl⟩
      simp only [List.length_take, List.length_ofFn, Nat.min_eq_left hk,
        show k + d + 1 - k = d + 1 by omega, List.getElem_cons_succ, List.getElem_drop,
        List.getElem_ofFn]; exact hge ⟨k + d, by omega⟩ (Nat.le_add_right k d)
  rw [NSym.flattenIntSeq_def, NSym.flattenIntSeq_def, heq, NSym.flattenIntList_append,
    NSym.flattenIntList_cons_zero, ← NSym.flattenIntList_append, List.take_append_drop]
private lemma sum_fin_succAbove_eq {m₁ m₂ : ℕ} (hm : m₁ = m₂ + 1) (f : Fin m₁ → ℕ)
    (g : Fin m₂ → ℕ) (k : ℕ) (hk : k ≤ m₂)
    (hlt : ∀ i : Fin m₂, i.1 < k → f ⟨i.1, hm ▸ Nat.lt_succ_of_lt i.2⟩ = g i)
    (hge : ∀ i : Fin m₂, k ≤ i.1 → f ⟨i.1 + 1, hm ▸ Nat.succ_lt_succ i.2⟩ = g i) :
    ∑ i : Fin m₁, f i = f ⟨k, hm ▸ Nat.lt_succ_of_le hk⟩ + ∑ i : Fin m₂, g i := by
  subst hm; rw [Fin.sum_univ_succAbove f ⟨k, Nat.lt_succ_of_le hk⟩]
  refine congrArg (f ⟨k, Nat.lt_succ_of_le hk⟩ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  by_cases hik : i.1 < k
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr hik)]; exact hlt i hik
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.mk_le_mk.mpr (not_lt.mp hik))]
    exact hge i (not_lt.mp hik)
private lemma sum_fin_eq_add_erase_of_ne {ℓ : ℕ} (f : Fin ℓ → ℕ) {r p : Fin ℓ} (hpr : p ≠ r) :
    ∑ i : Fin ℓ, f i = f r + f p + ∑ i ∈ (Finset.univ.erase r).erase p, f i := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ r),
    ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hpr, Finset.mem_univ p⟩)]; ring
theorem compWeight_eq_of_thc_content_eq {γ₁ γ₂ : List ℕ+} {T₁ : THC γ₁} {T₂ : THC γ₂}
    (h₁ : ∀ i, 0 ≤ T₁.delta i) (h₂ : ∀ i, 0 ≤ T₂.delta i) (hc : T₁.content = T₂.content) :
    NSym.compWeight γ₁ = NSym.compWeight γ₂ :=
  (compWeight_eq_of_mem_thcSet ((mem_thcSet_iff _ _ T₁).mpr ⟨h₁, hc⟩)).symm.trans
    (compWeight_eq_of_mem_thcSet ((mem_thcSet_iff _ _ T₂).mpr ⟨h₂, rfl⟩))
/-- Build a `BoundedIT m γ` from weakly increasing row lists with strictly increasing col `0`. -/
def mkBoundedITFromRows (m : ℕ) (γ : List ℕ+) (rows : Fin γ.length → List ℕ)
    (hlen : ∀ i : Fin γ.length, (rows i).length = γ[i].val)
    (hsort : ∀ i : Fin γ.length, (rows i).SortedLE)
    (hcol0 : ∀ i₁ i₂ : Fin γ.length, i₁ < i₂ →
      (rows i₁)[0]'(hlen i₁ ▸ γ[i₁].pos) < (rows i₂)[0]'(hlen i₂ ▸ γ[i₂].pos))
    (hbd : ∀ i : Fin γ.length, ∀ x ∈ rows i, x < m) : BoundedIT m γ :=
  ⟨{ entry := fun i j ↦ if h : (i, j) ∈ compDiagramList γ then
        (rows ⟨i, (mem_compDiagramList.mp h).1⟩)[j]'((hlen _).symm ▸ (mem_compDiagramList.mp h).2)
      else 0
     row_weak' := fun {i j₁ j₂} hj h₂ ↦ by
       have h₁ : (i, j₁) ∈ compDiagramList γ := mem_compDiagramList.mpr
         ⟨(mem_compDiagramList.mp h₂).1, hj.trans (mem_compDiagramList.mp h₂).2⟩
       simp only [h₁, h₂, ↓reduceDIte]
       exact List.sortedLE_iff_getElem_le_getElem_of_le.mp (hsort _) hj.le
     firstCol_strict' := fun {i₁ i₂} hi h₂ ↦ by
       have hi₂ := (mem_compDiagramList.mp h₂).1; have hi₁ := hi.trans hi₂
       simp only [firstCol_mem_compDiagramList hi₁, h₂, ↓reduceDIte]
       exact hcol0 ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hi
     zeros' := fun hn ↦ by simp [hn] },
   fun i j h ↦ by
     change (if h' : (i, j) ∈ compDiagramList γ then _ else 0) < m
     rw [dite_eq_left h]; exact hbd _ _ (List.getElem_mem _)⟩
theorem mkBoundedITFromRows_entry {m : ℕ} {γ : List ℕ+} {rows : Fin γ.length → List ℕ}
    {hlen hsort hcol0 hbd} (i : Fin γ.length) (j : Fin γ[i].val) :
    (mkBoundedITFromRows m γ rows hlen hsort hcol0 hbd).1 i.1 j.1 =
      (rows i)[j.1]'(by rw [hlen]; exact j.2) := by
  change (if h : (i.1, j.1) ∈ compDiagramList γ then _ else 0) = _
  rw [dite_eq_left (mem_compDiagramList.mpr ⟨i.2, j.2⟩)]
theorem mkBoundedITFromRows_getD {m : ℕ} {γ : List ℕ+} {rows : Fin γ.length → List ℕ}
    {hlen hsort hcol0 hbd} (i : Fin γ.length) (j : Fin γ[i].val) :
    (mkBoundedITFromRows m γ rows hlen hsort hcol0 hbd).1 i.1 j.1 = (rows i).getD j.1 0 := by
  rw [mkBoundedITFromRows_entry, List.getD_eq_getElem _ _ (by rw [hlen]; exact j.2)]
theorem tabRowList_mkBoundedITFromRows {m : ℕ} {γ : List ℕ+} {rows : Fin γ.length → List ℕ}
    {hlen hsort hcol0 hbd} (i : Fin γ.length) :
    tabRowList (mkBoundedITFromRows m γ rows hlen hsort hcol0 hbd).1 i = rows i :=
  List.ext_getElem (by simp [hlen]) fun j hj _ ↦ by
    rw [getElem_tabRowList]; exact mkBoundedITFromRows_entry i ⟨j, by simpa using hj⟩
private lemma sortedLE_take {l : List ℕ} (hs : l.SortedLE) (k : ℕ) : (l.take k).SortedLE :=
  List.sortedLE_iff_pairwise.mpr (hs.pairwise.sublist (List.take_sublist k l))
private lemma sortedLE_append_singleton {l : List ℕ} (hs : l.SortedLE) {v : ℕ}
    (hle : ∀ x ∈ l, x ≤ v) : (l ++ [v]).SortedLE :=
  List.sortedLE_iff_pairwise.mpr (List.pairwise_append.mpr
    ⟨hs.pairwise, List.pairwise_singleton _ _, fun x hx _ hy ↦ by simp_all⟩)
private lemma mem_tabRowList_lt {γ : List ℕ+} {m : ℕ} (S : BoundedIT m γ) (i : Fin γ.length)
    {x : ℕ} (hx : x ∈ tabRowList S.1 i) : x < m := by
  rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩; exact S.2 i.1 j.1 (mem_compDiagramList.mpr ⟨i.2, j.2⟩)
private lemma tabRowList_take_append_last {γ : List ℕ+} {m : ℕ} (S : BoundedIT m γ)
    (r : Fin γ.length) {v : ℕ} (hv : S.1 r.1 (γ[r].val - 1) = v) :
    (tabRowList S.1 r).take (γ[r].val - 1) ++ [v] = tabRowList S.1 r := by
  have hrpos : 0 < γ[r].val := γ[r].pos
  refine List.ext_getElem (by simp only [Fin.getElem_fin] at hrpos ⊢; simp; omega) fun j hj _ ↦ ?_
  rw [getElem_tabRowList]; by_cases hjt : j < γ[r].val - 1
  · rw [List.getElem_append_left (by simp only [Fin.getElem_fin] at hrpos hjt ⊢; simp; omega),
      List.getElem_take, getElem_tabRowList]
  · have hjeq : j = γ[r].val - 1 := by simp only [Fin.getElem_fin] at hj hjt ⊢; simp at hj; omega
    rw [List.getElem_append_right (by simp only [Fin.getElem_fin] at hrpos hjeq ⊢; simp; omega),
      List.getElem_singleton, hjeq, hv]
end PermAndListHelpers

/-! ### Row-Insertion, Cell-Shift, and Row-Deletion Transitions -/
section StepConstructions
/-- Row-insertion shape obtained by decrementing `γ[r]` and inserting `1` at index `k`. -/
def step4Shape (γ : List ℕ+) (k : ℕ) (hk : k ≤ γ.length) (r : Fin γ.length)
    (hr2 : 2 ≤ γ[r].val) : List ℕ+ :=
  List.ofFn fun i : Fin (γ.length + 1) ↦
    if hik : i.1 < k then
      if i.1 = r.1 then ⟨γ[r].val - 1, Nat.sub_pos_of_lt hr2⟩ else γ[i.1]'(hik.trans_le hk)
    else if heqk : i.1 = k then 1 else γ[i.1 - 1]'(by have := i.2; omega)
@[simp] theorem length_step4Shape (γ : List ℕ+) (k : ℕ) (hk : k ≤ γ.length) (r : Fin γ.length)
    (hr2 : 2 ≤ γ[r].val) : (step4Shape γ k hk r hr2).length = γ.length + 1 := by simp [step4Shape]
@[simp] theorem val_getElem_step4Shape (γ : List ℕ+) (k : ℕ) (hk : k ≤ γ.length) (r : Fin γ.length)
    (hr2 : 2 ≤ γ[r].val) (i : ℕ) (hi : i < (step4Shape γ k hk r hr2).length) :
    ((step4Shape γ k hk r hr2)[i]).val =
      if hik : i < k then if i = r.1 then γ[r].val - 1 else (γ[i]'(hik.trans_le hk)).val
      else if heqk : i = k then 1
      else (γ[i - 1]'(by have := Nat.lt_of_lt_of_eq hi (length_step4Shape ..); omega)).val := by
  simp only [step4Shape, List.getElem_ofFn]; split_ifs <;> simp_all
/-- Row-insertion bounded immaculate tableau `U` of shape `step4Shape γ k hk r hr2`. -/
def step4Tab {γ : List ℕ+} {m : ℕ} (S : BoundedIT m γ) (k : ℕ) (hk : k ≤ γ.length)
    (r : Fin γ.length) (_hrk : r.1 < k) (hr2 : 2 ≤ γ[r].val) (v : ℕ) (hvm : v < m) (_hk1 : 0 < k)
    (hcol0 : S.1 (k - 1) 0 < v) (hnext : ∀ _ : k < γ.length, v < S.1 k 0) :
    BoundedIT m (step4Shape γ k hk r hr2) :=
  let rows : Fin (step4Shape γ k hk r hr2).length → List ℕ := fun i ↦
    if hik : i.1 < k then
      if i.1 = r.1 then (tabRowList S.1 r).take (γ[r].val - 1)
      else tabRowList S.1 ⟨i.1, hik.trans_le hk⟩
    else if i.1 = k then [v]
    else tabRowList S.1 ⟨i.1 - 1, by have := Nat.lt_of_lt_of_eq i.2 (length_step4Shape ..); omega⟩
  have hlen (i : Fin (step4Shape γ k hk r hr2).length) :
      (rows i).length = (step4Shape γ k hk r hr2)[i].val := by
    dsimp only [rows]; simp only [Fin.getElem_fin, val_getElem_step4Shape]; split_ifs <;> simp
  mkBoundedITFromRows m (step4Shape γ k hk r hr2) rows hlen
    (fun i ↦ by
      dsimp [rows]; split_ifs <;> first
        | exact sortedLE_take (sortedLE_tabRowList _ _) _
        | exact sortedLE_tabRowList _ _
        | exact List.sortedLE_iff_pairwise.mpr (List.pairwise_singleton _ _))
    (fun i₁ i₂ hi ↦ by
      have col0 (i : Fin (step4Shape γ k hk r hr2).length) :
          (rows i)[0]'(hlen i ▸ (step4Shape γ k hk r hr2)[i].pos) =
            if i.1 < k then S.1 i.1 0 else if i.1 = k then v else S.1 (i.1 - 1) 0 := by
        dsimp [rows]; split_ifs with hik hir <;> simp [getElem_tabRowList, *]
      have hi' : i₁.1 < i₂.1 := hi; have hi₂_lt := Nat.lt_of_lt_of_eq i₂.2 (length_step4Shape ..)
      rw [col0 i₁, col0 i₂]; split_ifs with h1 h2 h2k h1k <;> try omega
      · exact S.1.firstCol_strict hi (firstCol_mem_compDiagramList (h2.trans_le hk))
      · rcases eq_or_lt_of_le (show i₁.1 ≤ k - 1 by omega) with heq | hlt
        · rwa [heq]
        · exact (S.1.firstCol_strict hlt (firstCol_mem_compDiagramList (by omega))).trans hcol0
      · exact S.1.firstCol_strict (by omega) (firstCol_mem_compDiagramList (by omega))
      · rcases eq_or_lt_of_le (show k ≤ i₂.1 - 1 by omega) with hkeq | hklt
        · rw [← hkeq]; exact hnext (by omega)
        · exact (hnext (by omega)).trans
            (S.1.firstCol_strict hklt (firstCol_mem_compDiagramList (by omega)))
      · exact S.1.firstCol_strict (by omega) (firstCol_mem_compDiagramList (by omega)))
    (fun i x hx ↦ by
      dsimp [rows] at hx; split_ifs at hx <;> first
        | exact mem_tabRowList_lt S r (List.mem_of_mem_take hx)
        | exact mem_tabRowList_lt S _ hx
        | exact (List.mem_singleton.mp hx) ▸ hvm)
theorem step4Tab_entry {γ : List ℕ+} {m : ℕ} (S : BoundedIT m γ) (k : ℕ) (hk : k ≤ γ.length)
    (r : Fin γ.length) (hrk : r.1 < k) (hr2 : 2 ≤ γ[r].val) (v : ℕ) (hvm : v < m) (hk1 : 0 < k)
    (hcol0 : S.1 (k - 1) 0 < v) (hnext : ∀ _ : k < γ.length, v < S.1 k 0) {i j : ℕ}
    (hi : i < (step4Shape γ k hk r hr2).length) (hj : j < ((step4Shape γ k hk r hr2)[i]'hi).val) :
    (step4Tab S k hk r hrk hr2 v hvm hk1 hcol0 hnext).1 i j =
      if i < k then S.1 i j else if i = k then v else S.1 (i - 1) j := by
  dsimp only [step4Tab]; rw [mkBoundedITFromRows_getD ⟨i, hi⟩ ⟨j, hj⟩]
  have hj' := hj; rw [val_getElem_step4Shape] at hj'; split_ifs with hik hir heqk
  · rw [dite_eq_left hik, ite_eq_left hir] at hj'; rw [List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_take, getElem_tabRowList]; exact congrArg (S.1 · j) hir.symm
  · rw [dite_eq_left hik, ite_eq_right hir] at hj'
    rw [List.getD_eq_getElem _ _ (by simp [hj']), getElem_tabRowList]
  · rw [dite_eq_right hik, dite_eq_left heqk] at hj'; simp [Nat.lt_one_iff.mp hj']
  · rw [dite_eq_right hik, dite_eq_right heqk] at hj'
    rw [List.getD_eq_getElem _ _ (by simp [hj']), getElem_tabRowList]
theorem content_step4Tab {γ : List ℕ+} {m : ℕ} (S : BoundedIT m γ) (k : ℕ) (hk : k ≤ γ.length)
    (r : Fin γ.length) (hrk : r.1 < k) (hr2 : 2 ≤ γ[r].val) (v : ℕ) (hvm : v < m) (hk1 : 0 < k)
    (hcol0 : S.1 (k - 1) 0 < v) (hnext : ∀ _ : k < γ.length, v < S.1 k 0)
    (hv : S.1 r.1 (γ[r].val - 1) = v) :
    (step4Tab S k hk r hrk hr2 v hvm hk1 hcol0 hnext).1.content = S.1.content := by
  ext c; set U := step4Tab S k hk r hrk hr2 v hvm hk1 hcol0 hnext
  rw [content_eq_sum_count_tabRowList, content_eq_sum_count_tabRowList,
    sum_fin_succAbove_eq (length_step4Shape ..) _ (fun i : Fin γ.length ↦ if i = r then
      ((tabRowList S.1 r).take (γ[r].val - 1)).count c else (tabRowList S.1 i).count c) k hk
      (fun i hik ↦ by dsimp [U, step4Tab]; rw [tabRowList_mkBoundedITFromRows, dite_eq_left hik]
                      by_cases hir : i = r <;> simp [hir, Fin.val_ne_of_ne])
      (fun i hik ↦ by
        have hir : i ≠ r := fun h ↦ by subst h; omega
        dsimp [U, step4Tab]; rw [tabRowList_mkBoundedITFromRows]; dsimp only
        rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hir]
        exact congrArg (fun x ↦ (tabRowList S.1 x).count c) (Fin.ext rfl))]
  dsimp [U, step4Tab]; rw [tabRowList_mkBoundedITFromRows]; dsimp only
  rw [dite_eq_right (lt_irrefl k), ite_eq_left rfl,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
    ← Finset.add_sum_erase Finset.univ (fun i : Fin γ.length ↦ (tabRowList S.1 i).count c)
      (Finset.mem_univ r),
    ite_eq_left rfl, Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.ne_of_mem_erase hi),
    ← add_assoc, add_comm ([v].count c), ← List.count_append]
  have htake := tabRowList_take_append_last S r hv
  simp only [Fin.getElem_fin] at htake ⊢; rw [htake]
/-- Row-insertion tunnel hook covering `V` of shape `step4Shape γ k hk r hr2`. -/
def step4THC {γ : List ℕ+} (T : THC γ) (k : ℕ) (hk : k ≤ γ.length) (r : Fin γ.length)
    (hr2 : 2 ≤ γ[r].val) (hk1 : 0 < k) : THC (step4Shape γ k hk r hr2) :=
  permToTHC _ (Equiv.permCongr (finCongr (length_step4Shape γ k hk r hr2).symm)
    (Equiv.swap ⟨k - 1, by omega⟩ ⟨k, Nat.lt_succ_of_le hk⟩ * extendPerm1 T.perm))
theorem step4THC_perm_eq {γ : List ℕ+} (T : THC γ) (k : ℕ) (hk : k ≤ γ.length) (r : Fin γ.length)
    (hr2 : 2 ≤ γ[r].val) (hk1 : 0 < k) (hfix : ∀ i : Fin γ.length, k ≤ i.1 → (T.perm i : ℕ) = i.1)
    (hpermr : (T.perm r : ℕ) = k - 1) (i : Fin (step4Shape γ k hk r hr2).length) :
    ((step4THC T k hk r hr2 hk1).perm i : ℕ) =
      if hik : i.1 < k then if i.1 = r.1 then k else (T.perm ⟨i.1, hik.trans_le hk⟩ : ℕ)
      else if i.1 = k then k - 1 else i.1 := by
  have hlen : (step4Shape γ k hk r hr2).length = γ.length + 1 := length_step4Shape ..
  dsimp [step4THC]; rw [perm_permToTHC]; change (Equiv.swap (⟨k - 1, by omega⟩ : Fin (γ.length + 1))
    ⟨k, Nat.lt_succ_of_le hk⟩ (extendPerm1 T.perm ⟨i.1, hlen ▸ i.2⟩) : ℕ) = _
  by_cases hik : i.1 < k
  · have hiγ : i.1 < γ.length := hik.trans_le hk
    rw [dite_eq_left hik, show extendPerm1 T.perm ⟨i.1, hlen ▸ i.2⟩ =
      ⟨(T.perm ⟨i.1, hiγ⟩ : ℕ), Nat.lt_succ_of_lt (T.perm _).2⟩ from
        Fin.ext (extendPerm1_apply_lt _ hiγ)]; by_cases hir : i.1 = r.1
    · rw [ite_eq_left hir, show (⟨(T.perm ⟨i.1, hiγ⟩ : ℕ), _⟩ : Fin (γ.length + 1)) =
        ⟨k - 1, by omega⟩ from Fin.ext (by
          dsimp; rw [show (⟨i.1, hiγ⟩ : Fin _) = r from Fin.ext hir, hpermr]),
        Equiv.swap_apply_left]
    · have hne1 : (T.perm ⟨i.1, hiγ⟩ : ℕ) ≠ k - 1 := fun h ↦
        hir (congrArg Fin.val (T.perm.injective (Fin.ext (h.trans hpermr.symm))))
      have hne2 : (T.perm ⟨i.1, hiγ⟩ : ℕ) ≠ k := fun h ↦ by
        by_cases hkl : k < γ.length <;> [have := congrArg Fin.val (T.perm.injective
          (Fin.ext (h.trans (hfix ⟨k, hkl⟩ le_rfl).symm))); have := (T.perm ⟨i.1, hiγ⟩).2]
        all_goals dsimp at *; omega
      rw [ite_eq_right hir, Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne hne1)
        (Fin.ne_of_val_ne hne2)]
  · rw [dite_eq_right hik]
    have hj_eq : extendPerm1 T.perm ⟨i.1, hlen ▸ i.2⟩ = ⟨i.1, hlen ▸ i.2⟩ := Fin.ext <| by
      by_cases him : i.1 < γ.length
      · rw [extendPerm1_apply_lt T.perm him, hfix ⟨i.1, him⟩ (not_lt.mp hik)]
      · simp [extendPerm1, him]; have := Nat.lt_of_lt_of_eq i.2 hlen; omega
    rw [hj_eq]; by_cases heqk : i.1 = k
    · rw [ite_eq_left heqk, show (⟨i.1, hlen ▸ i.2⟩ : Fin (γ.length + 1)) =
        ⟨k, Nat.lt_succ_of_le hk⟩ from Fin.ext heqk, Equiv.swap_apply_right]
    · rw [ite_eq_right heqk, Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
        (Fin.ne_of_val_ne heqk)]
theorem step4THC_delta_and_sgn {γ : List ℕ+} (T : THC γ) (k : ℕ) (hk : k ≤ γ.length)
    (r : Fin γ.length) (_hrk : r.1 < k) (hr2 : 2 ≤ γ[r].val) (hk1 : 0 < k)
    (hfix : ∀ i : Fin γ.length, k ≤ i.1 → (T.perm i : ℕ) = i.1) (hpermr : (T.perm r : ℕ) = k - 1)
    (hδ : ∀ i : Fin γ.length, 0 ≤ T.delta i) : let V := step4THC T k hk r hr2 hk1
    (∀ i, 0 ≤ V.delta i) ∧ V.content = T.content ∧ V.sgn = -T.sgn := by
  intro V; have hlen : (step4Shape γ k hk r hr2).length = γ.length + 1 := length_step4Shape ..
  have hdelta (i : Fin (step4Shape γ k hk r hr2).length) : V.delta i =
      if hik : i.1 < k then T.delta ⟨i.1, hik.trans_le hk⟩ else if i.1 = k then 0
      else T.delta ⟨i.1 - 1, by have := Nat.lt_of_lt_of_eq i.2 hlen; omega⟩ := by
    rw [V.delta_eq, step4THC_perm_eq T k hk r hr2 hk1 hfix hpermr i]
    simp only [Fin.getElem_fin, val_getElem_step4Shape]; split_ifs with hik hir h2 <;> try omega
    · rw [show (⟨i.1, hik.trans_le hk⟩ : Fin γ.length) = r from Fin.ext hir, T.delta_eq, hpermr]
      have := hr2; simp only [Fin.getElem_fin] at this ⊢; omega
    · rw [T.delta_eq]; dsimp
    · have hiγ : i.1 - 1 < γ.length := by have := Nat.lt_of_lt_of_eq i.2 hlen; omega
      rw [T.delta_eq, hfix ⟨i.1 - 1, hiγ⟩ (by dsimp; omega)]; dsimp; omega
  refine ⟨fun i ↦ by rw [hdelta i]; split_ifs <;> first | exact hδ _ | exact le_rfl, ?_, ?_⟩
  · rw [TunnelHookCovering.content_def, TunnelHookCovering.content_def]
    exact flattenIntSeq_eq_of_insert_zero hlen V.delta T.delta k hk (by rw [hdelta]; simp)
      (fun i hi ↦ by rw [hdelta]; simp [hi])
      (fun i hi ↦ by rw [hdelta]; simp [show ¬ i.1 + 1 < k by omega, show i.1 + 1 ≠ k by omega])
  · rw [V.sgn_eq, T.sgn_eq]; dsimp [V, step4THC]; rw [perm_permToTHC, Equiv.Perm.sign_permCongr,
      map_mul, Equiv.Perm.sign_swap (by simp [Fin.ext_iff]; omega), extendPerm1_sign]; simp
/-- Cell-shift shape obtained by decrementing `γ[r]` and incrementing `γ[p]`. -/
def step5aShape (γ : List ℕ+) (r p : Fin γ.length) (hr2 : 2 ≤ γ[r].val) : List ℕ+ :=
  List.ofFn fun i : Fin γ.length ↦ if i = r then ⟨γ[r].val - 1, Nat.sub_pos_of_lt hr2⟩
    else if i = p then ⟨γ[p].val + 1, Nat.succ_pos _⟩ else γ[i]
@[simp] theorem length_step5aShape (γ : List ℕ+) (r p : Fin γ.length) (hr2 : 2 ≤ γ[r].val) :
    (step5aShape γ r p hr2).length = γ.length := by simp [step5aShape]
@[simp] theorem val_getElem_step5aShape (γ : List ℕ+) (r p : Fin γ.length) (hr2 : 2 ≤ γ[r].val)
    (i : ℕ) (hi : i < (step5aShape γ r p hr2).length) : ((step5aShape γ r p hr2)[i]).val =
      if i = r.1 then γ[r].val - 1 else if i = p.1 then γ[p].val + 1
      else (γ[i]'(Nat.lt_of_lt_of_eq hi (length_step5aShape ..))).val := by
  by_cases hir : i = r.1 <;> by_cases hip : i = p.1 <;> simp_all [step5aShape, Fin.ext_iff]
/-- Cell-shift bounded immaculate tableau `U` of shape `step5aShape γ r p hr2`. -/
def step5aTab {γ : List ℕ+} {m : ℕ} (S : BoundedIT m γ) (r p : Fin γ.length) (_hpr : p ≠ r)
    (hr2 : 2 ≤ γ[r].val) (v : ℕ) (hvm : v < m) (hp_le : ∀ j < γ[p].val, S.1 p.1 j ≤ v) :
    BoundedIT m (step5aShape γ r p hr2) :=
  let hlenS : (step5aShape γ r p hr2).length = γ.length := length_step5aShape ..
  let rows : Fin (step5aShape γ r p hr2).length → List ℕ := fun i ↦
    let i₀ : Fin γ.length := ⟨i.1, hlenS ▸ i.2⟩
    if i₀ = r then (tabRowList S.1 r).take (γ[r].val - 1)
    else if i₀ = p then tabRowList S.1 p ++ [v] else tabRowList S.1 i₀
  have hlen (i : Fin (step5aShape γ r p hr2).length) :
      (rows i).length = (step5aShape γ r p hr2)[i].val := by
    dsimp only [rows]; simp only [Fin.getElem_fin, val_getElem_step5aShape]
    split_ifs <;> simp_all [Fin.ext_iff]
  mkBoundedITFromRows m (step5aShape γ r p hr2) rows hlen
    (fun i ↦ by
      dsimp [rows]; split_ifs
      · exact sortedLE_take (sortedLE_tabRowList _ _) _
      · exact sortedLE_append_singleton (sortedLE_tabRowList _ _) fun x hx ↦
          let ⟨j, hj⟩ := List.mem_ofFn.mp hx; hj ▸ hp_le j.1 j.2
      · exact sortedLE_tabRowList _ _)
    (fun i₁ i₂ hi ↦ by
      have col0 (i : Fin (step5aShape γ r p hr2).length) :
          (rows i)[0]'(hlen i ▸ (step5aShape γ r p hr2)[i].pos) = S.1 i.1 0 := by
        dsimp [rows]; simp only [Fin.ext_iff]; split_ifs with hir hip <;>
          simp [List.getElem_take, List.getElem_append_left, getElem_tabRowList, *]
      rw [col0 i₁, col0 i₂]
      exact S.1.firstCol_strict hi (firstCol_mem_compDiagramList (hlenS ▸ i₂.2)))
    (fun i x hx ↦ by
      dsimp [rows] at hx; split_ifs at hx
      · exact mem_tabRowList_lt S r (List.mem_of_mem_take hx)
      · rcases List.mem_append.mp hx with h | h <;>
          [exact mem_tabRowList_lt S p h; exact (List.mem_singleton.mp h) ▸ hvm]
      · exact mem_tabRowList_lt S _ hx)
theorem step5aTab_entry {γ : List ℕ+} {m : ℕ} (S : BoundedIT m γ) (r p : Fin γ.length)
    (hpr : p ≠ r) (hr2 : 2 ≤ γ[r].val) (v : ℕ) (hvm : v < m) (hp_le : ∀ j < γ[p].val, S.1 p.1 j ≤ v)
    {i j : ℕ} (hi : i < (step5aShape γ r p hr2).length)
    (hj : j < ((step5aShape γ r p hr2)[i]'hi).val) :
    (step5aTab S r p hpr hr2 v hvm hp_le).1 i j =
      if i = p.1 ∧ j = γ[p].val then v else S.1 i j := by
  dsimp only [step5aTab]; rw [mkBoundedITFromRows_getD ⟨i, hi⟩ ⟨j, hj⟩]
  have hj' := hj; rw [val_getElem_step5aShape] at hj'; simp only [Fin.ext_iff]
  split_ifs with hir hc hip hc2 hc3
  · exact absurd (hc.1.symm.trans hir) (Fin.val_ne_of_ne hpr)
  · rw [ite_eq_left hir] at hj'; rw [List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_take, getElem_tabRowList]; exact congrArg (S.1 · j) hir.symm
  · rw [List.getD_eq_getElem _ _ (by simp [Fin.getElem_fin, hc2.2]),
      List.getElem_append_right (by simp [Fin.getElem_fin, hc2.2])]; simp [Fin.getElem_fin, hc2.2]
  · rw [ite_eq_right hir, ite_eq_left hip] at hj'
    have hjlt : j < (γ[p.1]'p.2).val := by
      have : j ≠ γ[p].val := fun h ↦ hc2 ⟨hip, h⟩; simp only [Fin.getElem_fin] at *; omega
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp [hjlt]),
      getElem_tabRowList]; exact congrArg (S.1 · j) hip.symm
  · exact absurd hc3.1 hip
  · rw [ite_eq_right hir, ite_eq_right hip] at hj'
    rw [List.getD_eq_getElem _ _ (by simp [hj']), getElem_tabRowList]
theorem content_step5aTab {γ : List ℕ+} {m : ℕ} (S : BoundedIT m γ) (r p : Fin γ.length)
    (hpr : p ≠ r) (hr2 : 2 ≤ γ[r].val) (v : ℕ) (hvm : v < m)
    (hp_le : ∀ j < γ[p].val, S.1 p.1 j ≤ v) (hv : S.1 r.1 (γ[r].val - 1) = v) :
    (step5aTab S r p hpr hr2 v hvm hp_le).1.content = S.1.content := by
  ext c; set U := step5aTab S r p hpr hr2 v hvm hp_le
  have hlen : (step5aShape γ r p hr2).length = γ.length := length_step5aShape ..
  rw [content_eq_sum_count_tabRowList, content_eq_sum_count_tabRowList,
    Fintype.sum_equiv (finCongr hlen) (fun i ↦ (tabRowList U.1 i).count c)
      (fun i : Fin γ.length ↦ (tabRowList U.1 ⟨i.1, hlen.symm ▸ i.2⟩).count c) (fun _ ↦ rfl),
    sum_fin_eq_add_erase_of_ne _ hpr, sum_fin_eq_add_erase_of_ne _ hpr,
    Finset.sum_congr rfl (g := fun i : Fin γ.length ↦ (tabRowList S.1 i).count c) fun i hi ↦ by
      dsimp [U, step5aTab]; rw [tabRowList_mkBoundedITFromRows,
        ite_eq_right (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)),
        ite_eq_right (Finset.ne_of_mem_erase hi)]]
  dsimp [U, step5aTab]; rw [tabRowList_mkBoundedITFromRows, ite_eq_left rfl,
    tabRowList_mkBoundedITFromRows, ite_eq_right hpr, ite_eq_left rfl, List.count_append,
    ← add_assoc, add_comm _ ([v].count c), ← add_assoc, add_comm ([v].count c), ← List.count_append]
  have htake := tabRowList_take_append_last S r hv
  simp only [Fin.getElem_fin] at htake ⊢; rw [htake]
/-- Cell-shift tunnel hook covering `V` of shape `step5aShape γ r p hr2`. -/
def step5aTHC {γ : List ℕ+} (T : THC γ) (r p : Fin γ.length) (hr2 : 2 ≤ γ[r].val) (q : ℕ)
    (hq : q + 1 < γ.length) : THC (step5aShape γ r p hr2) :=
  permToTHC _ (Equiv.permCongr (finCongr (length_step5aShape γ r p hr2).symm)
    (Equiv.swap ⟨q, by omega⟩ ⟨q + 1, hq⟩ * T.perm))
theorem step5aTHC_perm_eq {γ : List ℕ+} (T : THC γ) (r p : Fin γ.length) (hr2 : 2 ≤ γ[r].val)
    (q : ℕ) (hq : q + 1 < γ.length) (i : Fin (step5aShape γ r p hr2).length) :
    ((step5aTHC T r p hr2 q hq).perm i : ℕ) = ((Equiv.swap (⟨q, by omega⟩ : Fin γ.length)
      ⟨q + 1, hq⟩ * T.perm) ⟨i.1, (length_step5aShape γ r p hr2) ▸ i.2⟩ : ℕ) := by
  dsimp [step5aTHC]; rw [perm_permToTHC]; rfl
theorem step5aTHC_delta_and_sgn {γ : List ℕ+} (T : THC γ) (r p : Fin γ.length) (hr2 : 2 ≤ γ[r].val)
    (q : ℕ) (hq : q + 1 < γ.length) (hpermr : (T.perm r : ℕ) = q)
    (hpermp : (T.perm p : ℕ) = q + 1) : let V := step5aTHC T r p hr2 q hq
    (∀ i, V.delta i = T.delta ⟨i.1, (length_step5aShape γ r p hr2) ▸ i.2⟩) ∧
      V.content = T.content ∧ V.sgn = -T.sgn := by
  intro V; have hlen : (step5aShape γ r p hr2).length = γ.length := length_step5aShape ..
  have hdelta (i : Fin (step5aShape γ r p hr2).length) : V.delta i = T.delta ⟨i.1, hlen ▸ i.2⟩ := by
    rw [V.delta_eq, step5aTHC_perm_eq, Equiv.Perm.mul_apply]
    simp only [Fin.getElem_fin, val_getElem_step5aShape]; by_cases hir : i.1 = r.1
    · rw [ite_eq_left hir, show (⟨i.1, hlen ▸ i.2⟩ : Fin γ.length) = r from Fin.ext hir,
        T.delta_eq, show T.perm r = ⟨q, by omega⟩ from Fin.ext hpermr, Equiv.swap_apply_left]
      have := hr2; simp only [Fin.getElem_fin] at this ⊢; omega
    · rw [ite_eq_right hir]; by_cases hip : i.1 = p.1
      · rw [ite_eq_left hip, show (⟨i.1, hlen ▸ i.2⟩ : Fin γ.length) = p from Fin.ext hip,
          T.delta_eq, show T.perm p = ⟨q + 1, hq⟩ from Fin.ext hpermp, Equiv.swap_apply_right]
        simp only [Fin.getElem_fin]; omega
      · rw [ite_eq_right hip, T.delta_eq, Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ hir (congrArg Fin.val (T.perm.injective (h.trans (Fin.ext hpermr.symm)))))
          (fun h ↦ hip (congrArg Fin.val (T.perm.injective (h.trans (Fin.ext hpermp.symm)))))]
        dsimp
  refine ⟨hdelta, ?_, ?_⟩
  · rw [TunnelHookCovering.content_def, TunnelHookCovering.content_def, NSym.flattenIntSeq_def,
      NSym.flattenIntSeq_def]
    exact congrArg _ (List.ext_getElem (by simp [hlen]) fun j hj1 _ ↦ by
      rw [List.getElem_ofFn, List.getElem_ofFn]; exact hdelta ⟨j, by simpa using hj1⟩)
  · rw [V.sgn_eq, T.sgn_eq]; dsimp [V, step5aTHC]; rw [perm_permToTHC, Equiv.Perm.sign_permCongr,
      map_mul, Equiv.Perm.sign_swap (by simp [Fin.ext_iff])]; simp
/-- Row-deletion shape obtained by incrementing `γ[p]` and removing singleton row `k₁`. -/
def step5bShape (γ : List ℕ+) (k₁ : ℕ) (p : Fin γ.length) : List ℕ+ :=
  List.ofFn fun i : Fin (γ.length - 1) ↦
    if i.1 < k₁ then if i.1 = p.1 then ⟨γ[p].val + 1, Nat.succ_pos _⟩
      else γ[i.1]'(by have := i.2; omega) else γ[i.1 + 1]'(by have := i.2; omega)
@[simp] theorem length_step5bShape (γ : List ℕ+) (k₁ : ℕ) (p : Fin γ.length) :
    (step5bShape γ k₁ p).length = γ.length - 1 := by simp [step5bShape]
@[simp] theorem val_getElem_step5bShape (γ : List ℕ+) (k₁ : ℕ) (p : Fin γ.length) (i : ℕ)
    (hi : i < (step5bShape γ k₁ p).length) : ((step5bShape γ k₁ p)[i]).val =
      if i < k₁ then if i = p.1 then γ[p].val + 1
        else (γ[i]'(by have := Nat.lt_of_lt_of_eq hi (length_step5bShape ..); omega)).val
      else (γ[i + 1]'(by have := Nat.lt_of_lt_of_eq hi (length_step5bShape ..); omega)).val := by
  simp only [step5bShape, List.getElem_ofFn]; split_ifs <;> simp_all
/-- Row-deletion bounded immaculate tableau `U` of shape `step5bShape γ k₁ p`. -/
def step5bTab {γ : List ℕ+} {m : ℕ} (S : BoundedIT m γ) (k₁ : ℕ) (hk₁ : k₁ < γ.length)
    (p : Fin γ.length) (_hp : p.1 < k₁) (v : ℕ) (hvm : v < m)
    (hp_le : ∀ j < γ[p].val, S.1 p.1 j ≤ v) : BoundedIT m (step5bShape γ k₁ p) :=
  let rows : Fin (step5bShape γ k₁ p).length → List ℕ := fun i ↦
    if hik : i.1 < k₁ then
      if i.1 = p.1 then tabRowList S.1 p ++ [v] else tabRowList S.1 ⟨i.1, hik.trans hk₁⟩
    else tabRowList S.1 ⟨i.1 + 1, by have := Nat.lt_of_lt_of_eq i.2 (length_step5bShape ..); omega⟩
  have hlen (i : Fin (step5bShape γ k₁ p).length) :
      (rows i).length = (step5bShape γ k₁ p)[i].val := by
    dsimp only [rows]; simp only [Fin.getElem_fin, val_getElem_step5bShape]; split_ifs <;> simp
  mkBoundedITFromRows m (step5bShape γ k₁ p) rows hlen
    (fun i ↦ by
      dsimp [rows]; split_ifs <;> first
        | exact sortedLE_tabRowList _ _
        | exact sortedLE_append_singleton (sortedLE_tabRowList _ _) fun x hx ↦
            let ⟨j, hj⟩ := List.mem_ofFn.mp hx; hj ▸ hp_le j.1 j.2)
    (fun i₁ i₂ hi ↦ by
      have col0 (i : Fin (step5bShape γ k₁ p).length) :
          (rows i)[0]'(hlen i ▸ (step5bShape γ k₁ p)[i].pos) =
            S.1 (if i.1 < k₁ then i.1 else i.1 + 1) 0 := by
        dsimp [rows]; split_ifs with hik hip <;>
          simp [List.getElem_append_left, getElem_tabRowList, *]
      have hi₂_lt := Nat.lt_of_lt_of_eq i₂.2 (length_step5bShape ..)
      have hi' : i₁.1 < i₂.1 := hi; rw [col0 i₁, col0 i₂]
      exact S.1.firstCol_strict (by split_ifs <;> omega)
        (firstCol_mem_compDiagramList (by split_ifs <;> omega)))
    (fun i x hx ↦ by
      dsimp [rows] at hx; split_ifs at hx <;> try exact mem_tabRowList_lt S _ hx
      rcases List.mem_append.mp hx with h | h <;>
        [exact mem_tabRowList_lt S p h; exact (List.mem_singleton.mp h) ▸ hvm])
theorem step5bTab_entry {γ : List ℕ+} {m : ℕ} (S : BoundedIT m γ) (k₁ : ℕ) (hk₁ : k₁ < γ.length)
    (p : Fin γ.length) (hp : p.1 < k₁) (v : ℕ) (hvm : v < m) (hp_le : ∀ j < γ[p].val, S.1 p.1 j ≤ v)
    {i j : ℕ} (hi : i < (step5bShape γ k₁ p).length) (hj : j < ((step5bShape γ k₁ p)[i]'hi).val) :
    (step5bTab S k₁ hk₁ p hp v hvm hp_le).1 i j =
      if i < k₁ then (if i = p.1 ∧ j = γ[p].val then v else S.1 i j) else S.1 (i + 1) j := by
  dsimp only [step5bTab]; rw [mkBoundedITFromRows_getD ⟨i, hi⟩ ⟨j, hj⟩]
  have hj' := hj; rw [val_getElem_step5bShape] at hj'; split_ifs with hik hip hcond hcond2
  · rw [List.getD_eq_getElem _ _ (by simp [hcond.2]), List.getElem_append_right (by simp [hcond.2])]
    simp [hcond.2]
  · rw [ite_eq_left hik, ite_eq_left hip] at hj'
    have hjlt : j < (γ[p.1]'p.2).val := by
      have hjne : j ≠ γ[p].val := fun h ↦ hcond ⟨hip, h⟩; simp only [Fin.getElem_fin] at *; omega
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp [hjlt]),
      getElem_tabRowList]; exact congrArg (S.1 · j) hip.symm
  · exact absurd hcond2.1 hip
  · rw [ite_eq_left hik, ite_eq_right hip] at hj'
    rw [List.getD_eq_getElem _ _ (by simp [hj']), getElem_tabRowList]
  · rw [ite_eq_right hik] at hj'; rw [List.getD_eq_getElem _ _ (by simp [hj']), getElem_tabRowList]
theorem content_step5bTab {γ : List ℕ+} {m : ℕ} (S : BoundedIT m γ) (k₁ : ℕ) (hk₁ : k₁ < γ.length)
    (p : Fin γ.length) (hp : p.1 < k₁) (v : ℕ) (hvm : v < m) (hp_le : ∀ j < γ[p].val, S.1 p.1 j ≤ v)
    (hγ1 : γ[k₁].val = 1) (hv : S.1 k₁ 0 = v) :
    (step5bTab S k₁ hk₁ p hp v hvm hp_le).1.content = S.1.content := by
  ext c; set U := step5bTab S k₁ hk₁ p hp v hvm hp_le
  have hlen : γ.length = (γ.length - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hlenU : (step5bShape γ k₁ p).length = γ.length - 1 := length_step5bShape ..
  let g : Fin (γ.length - 1) → ℕ := fun i ↦ if i.1 < k₁ then
    (tabRowList S.1 ⟨i.1, by omega⟩).count c else (tabRowList S.1 ⟨i.1 + 1, by omega⟩).count c
  rw [content_eq_sum_count_tabRowList, content_eq_sum_count_tabRowList,
    Fintype.sum_equiv (finCongr hlen) (fun i ↦ (tabRowList S.1 i).count c)
      (fun i : Fin ((γ.length - 1) + 1) ↦ (tabRowList S.1 ⟨i.1, by omega⟩).count c) (fun _ ↦ rfl),
    Fintype.sum_equiv (finCongr hlenU) (fun i ↦ (tabRowList U.1 i).count c)
      (fun i : Fin (γ.length - 1) ↦ (tabRowList U.1 ⟨i.1, hlenU.symm ▸ i.2⟩).count c) (fun _ ↦ rfl),
    sum_fin_succAbove_eq rfl _ g k₁ (by omega) (fun i hi ↦ by simp [g, hi])
      (fun i hi ↦ by simp [g, not_lt.mpr hi])]
  have hkf : tabRowList S.1 ⟨k₁, by omega⟩ = [v] := List.ext_getElem (by simp [hγ1]) fun j hj _ ↦ by
    simp only [length_tabRowList, Fin.getElem_fin, hγ1, Nat.lt_one_iff] at hj
    subst hj; simp [getElem_tabRowList, hv]
  let p' : Fin (γ.length - 1) := ⟨p.1, by omega⟩
  rw [hkf, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p'),
    ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ p'),
    Finset.sum_congr rfl (g := g) fun i hi ↦ by
      have hne : i.1 ≠ p.1 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hi)
      dsimp [U, step5bTab, g]; rw [tabRowList_mkBoundedITFromRows]
      by_cases hik : i.1 < k₁ <;> simp [hik, hne]]
  dsimp [U, step5bTab, g]; rw [tabRowList_mkBoundedITFromRows, dite_eq_left (by dsimp [p']; omega),
    ite_eq_left rfl, List.count_append]; simp [p', hp]; omega
/-- Row-deletion tunnel hook covering `V` of shape `step5bShape γ k₁ p`. -/
def step5bTHC {γ : List ℕ+} (T : THC γ) (k₁ : ℕ) (hk₁ : k₁ < γ.length) (p : Fin γ.length)
    (hfix : ∀ i : Fin γ.length, k₁ < i.1 → (T.perm i : ℕ) = i.1)
    (hpermr : (T.perm ⟨k₁, hk₁⟩ : ℕ) = k₁ - 1) (hk1_pos : 0 < k₁) : THC (step5bShape γ k₁ p) :=
  have hlen : γ.length = (γ.length - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  let τ : Equiv.Perm (Fin ((γ.length - 1) + 1)) := Equiv.permCongr (finCongr hlen)
    (Equiv.swap (⟨k₁ - 1, by omega⟩ : Fin γ.length) ⟨k₁, hk₁⟩ * T.perm)
  have hlast : τ (Fin.last (γ.length - 1)) = Fin.last (γ.length - 1) := Fin.ext <| by
    change (Equiv.swap (⟨k₁ - 1, by omega⟩ : Fin γ.length) ⟨k₁, hk₁⟩
      (T.perm ⟨γ.length - 1, by omega⟩) : ℕ) = γ.length - 1
    rcases eq_or_lt_of_le (show k₁ ≤ γ.length - 1 by omega) with hkeq | hklt
    · rw [show (⟨γ.length - 1, by omega⟩ : Fin γ.length) = ⟨k₁, hk₁⟩ from Fin.ext hkeq.symm,
        show T.perm ⟨k₁, hk₁⟩ = ⟨k₁ - 1, by omega⟩ from Fin.ext hpermr, Equiv.swap_apply_left]
      exact hkeq
    · rw [show T.perm ⟨γ.length - 1, by omega⟩ = ⟨γ.length - 1, by omega⟩ from
        Fin.ext (hfix ⟨γ.length - 1, by omega⟩ hklt), Equiv.swap_apply_of_ne_of_ne
          (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))]
  permToTHC _ (Equiv.permCongr (finCongr (length_step5bShape γ k₁ p).symm)
    (restrictPermLast τ hlast))
theorem step5bTHC_perm_eq {γ : List ℕ+} (T : THC γ) (k₁ : ℕ) (hk₁ : k₁ < γ.length)
    (p : Fin γ.length) (hfix : ∀ i : Fin γ.length, k₁ < i.1 → (T.perm i : ℕ) = i.1)
    (hpermr : (T.perm ⟨k₁, hk₁⟩ : ℕ) = k₁ - 1) (hk1_pos : 0 < k₁) (hpermp : (T.perm p : ℕ) = k₁)
    (i : Fin (step5bShape γ k₁ p).length) :
    ((step5bTHC T k₁ hk₁ p hfix hpermr hk1_pos).perm i : ℕ) =
      if i.1 = p.1 then k₁ - 1 else if i.1 < k₁ then
        (T.perm ⟨i.1, by have := Nat.lt_of_lt_of_eq i.2 (length_step5bShape ..); omega⟩ : ℕ)
      else i.1 := by
  have hi_lt : i.1 < γ.length := by have := Nat.lt_of_lt_of_eq i.2 (length_step5bShape ..); omega
  simp only [step5bTHC, perm_permToTHC, Equiv.permCongr_apply, finCongr_apply, finCongr_symm,
    Fin.val_cast, restrictPermLast_apply_val]
  change (Equiv.swap (⟨k₁ - 1, by omega⟩ : Fin γ.length) ⟨k₁, hk₁⟩ (T.perm ⟨i.1, hi_lt⟩) : ℕ) = _
  by_cases hip : i.1 = p.1
  · rw [show (⟨i.1, hi_lt⟩ : Fin γ.length) = p from Fin.ext hip,
      show T.perm p = ⟨k₁, hk₁⟩ from Fin.ext hpermp, Equiv.swap_apply_right, ite_eq_left hip]
  · rw [ite_eq_right hip]; by_cases hik : i.1 < k₁
    · have hne1 : T.perm ⟨i.1, hi_lt⟩ ≠ ⟨k₁ - 1, by omega⟩ := fun h ↦ by
        have h2 := congrArg Fin.val (T.perm.injective (h.trans (Fin.ext hpermr.symm)))
        dsimp at h2; omega
      have hne2 : T.perm ⟨i.1, hi_lt⟩ ≠ ⟨k₁, hk₁⟩ := fun h ↦
        hip (congrArg Fin.val (T.perm.injective (h.trans (Fin.ext hpermp.symm))))
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, ite_eq_left hik]
    · rw [ite_eq_right hik]; rcases eq_or_lt_of_le (not_lt.mp hik) with hkeq | hklt
      · rw [show (⟨i.1, hi_lt⟩ : Fin γ.length) = ⟨k₁, hk₁⟩ from Fin.ext hkeq.symm,
          show T.perm ⟨k₁, hk₁⟩ = ⟨k₁ - 1, by omega⟩ from Fin.ext hpermr, Equiv.swap_apply_left]
        exact hkeq
      · rw [show T.perm ⟨i.1, hi_lt⟩ = ⟨i.1, hi_lt⟩ from Fin.ext (hfix ⟨i.1, hi_lt⟩ hklt),
          Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
            (Fin.ne_of_val_ne (by dsimp; omega))]
theorem step5bTHC_delta_and_sgn {γ : List ℕ+} (T : THC γ) (k₁ : ℕ) (hk₁ : k₁ < γ.length)
    (p : Fin γ.length) (hp : p.1 < k₁) (hfix : ∀ i : Fin γ.length, k₁ < i.1 → (T.perm i : ℕ) = i.1)
    (hpermr : (T.perm ⟨k₁, hk₁⟩ : ℕ) = k₁ - 1) (hpermp : (T.perm p : ℕ) = k₁) (hk1_pos : 0 < k₁)
    (hγ1 : γ[k₁].val = 1) (hδ : ∀ i : Fin γ.length, 0 ≤ T.delta i) :
    let V := step5bTHC T k₁ hk₁ p hfix hpermr hk1_pos
    (∀ i, 0 ≤ V.delta i) ∧ V.content = T.content ∧ V.sgn = -T.sgn := by
  intro V; have hlenU : γ.length = (step5bShape γ k₁ p).length + 1 := by simp; omega
  have hi_lt (i : Fin (step5bShape γ k₁ p).length) : i.1 < γ.length := by omega
  have hdelta (i : Fin (step5bShape γ k₁ p).length) :
      V.delta i = if i.1 < k₁ then T.delta ⟨i.1, hi_lt i⟩ else T.delta ⟨i.1 + 1, by omega⟩ := by
    rw [V.delta_eq, step5bTHC_perm_eq T k₁ hk₁ p hfix hpermr hk1_pos hpermp i]
    simp only [Fin.getElem_fin, val_getElem_step5bShape]; split_ifs with hik hip hip2
    · rw [show (⟨i.1, hi_lt i⟩ : Fin γ.length) = p from Fin.ext hip, T.delta_eq, hpermp]
      simp only [Fin.getElem_fin]; omega
    · rw [T.delta_eq]; simp only [Fin.getElem_fin]
    · exact absurd (hip2.symm ▸ hp) hik
    · rw [T.delta_eq, hfix ⟨i.1 + 1, by omega⟩ (by dsimp; omega)]; simp only [Fin.getElem_fin]
      dsimp; omega
  refine ⟨fun i ↦ by rw [hdelta i]; split_ifs <;> exact hδ _, ?_, ?_⟩
  · rw [TunnelHookCovering.content_def, TunnelHookCovering.content_def]
    exact (flattenIntSeq_eq_of_insert_zero hlenU T.delta V.delta k₁ (by omega)
      (by rw [T.delta_eq, hpermr, Fin.getElem_fin]; dsimp; rw [hγ1]; omega)
      (fun i hi ↦ by rw [hdelta]; simp [hi]) (fun i hi ↦ by rw [hdelta]; simp [not_lt.mpr hi])).symm
  · rw [V.sgn_eq, T.sgn_eq]; dsimp [V, step5bTHC]; rw [perm_permToTHC, Equiv.Perm.sign_permCongr,
      restrictPermLast_sign, Equiv.Perm.sign_permCongr, map_mul,
      Equiv.Perm.sign_swap (by simp [Fin.ext_iff]; omega)]; simp
end StepConstructions
end Papers.arxiv_2511_18156
