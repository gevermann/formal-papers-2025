module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Ramanujam, Vaishnavi Sundararajan, S P
   Suresh, "Protocol insecurity with finitely many sessions and XOR", arXiv:2506.24072,
   https://arxiv.org/abs/2506.24072. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_24072.SmallSubst

/-!
# Order-Preserving Atom Compression (`Term.mapAtom`)

This module develops simultaneous order-preserving renaming of variables and names/keys
(`Term.mapAtom`) and proves that strictly monotone atom compression preserves `Term.cmp`,
`Term.IsNormalized 0`, `Term.nf 0`, `Term.subterms`, and Dolev-Yao-XOR derivability
(`Derivation.Derives`). It is used by `BoundedAttack.lean` to establish the bounded-atom,
bounded-DAG-size attack existence theorem for Section 3.4 (`main.tex:755–759`).

## Main definitions

* `Papers.arxiv_2506_24072.Term.mapAtom`: simultaneous renaming of variables and names/keys.
* `Papers.arxiv_2506_24072.Term.AtomsIn`: predicate that all variables lie in `Vset` and all
  names/keys lie in `Nset`.

## Main results

* `Papers.arxiv_2506_24072.Term.isNormalized_mapAtom`, `Term.mapAtom_nf`,
  `Term.subterms_mapAtom_of_normalized`: preservation of normal forms and subterms under strictly
  monotone atom renaming.
* `Papers.arxiv_2506_24072.derives_mapAtom`: preservation of Dolev-Yao-XOR derivability under
  strictly monotone atom renaming.
-/

public section

namespace Papers.arxiv_2506_24072

/-! ### Atom renaming `Term.mapAtom` and `Term.AtomsIn` -/

namespace Term

mutual
  /-- Simultaneously rename variables by `fV` and names/keys by `fN`. -/
  def mapAtom (fV fN : ℕ → ℕ) : Term ℕ ℕ ℕ → Term ℕ ℕ ℕ
    | .var x => .var (fV x)
    | .name a => .name (fN a)
    | .pk k => .pk (fN k)
    | .pair u v => .pair (mapAtom fV fN u) (mapAtom fV fN v)
    | .senc u v => .senc (mapAtom fV fN u) (mapAtom fV fN v)
    | .aenc u k => .aenc (mapAtom fV fN u) (fN k)
    | .xor ts => .xor (mapAtomList fV fN ts)

  /-- Map `mapAtom` over a list of terms. -/
  def mapAtomList (fV fN : ℕ → ℕ) : List (Term ℕ ℕ ℕ) → List (Term ℕ ℕ ℕ)
    | [] => []
    | t :: ts => mapAtom fV fN t :: mapAtomList fV fN ts
end

private theorem mapAtomList_eq_map (fV fN : ℕ → ℕ) (ts : List (Term ℕ ℕ ℕ)) :
    mapAtomList fV fN ts = ts.map (mapAtom fV fN) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [mapAtomList, ih]

@[simp] theorem mapAtom_var (fV fN : ℕ → ℕ) (x : ℕ) :
    mapAtom fV fN (.var x) = .var (fV x) := by simp [mapAtom]
@[simp] theorem mapAtom_name (fV fN : ℕ → ℕ) (a : ℕ) :
    mapAtom fV fN (.name a) = .name (fN a) := by simp [mapAtom]
@[simp] theorem mapAtom_pk (fV fN : ℕ → ℕ) (k : ℕ) :
    mapAtom fV fN (.pk k) = .pk (fN k) := by simp [mapAtom]
@[simp] theorem mapAtom_pair (fV fN : ℕ → ℕ) (u v : Term ℕ ℕ ℕ) :
    mapAtom fV fN (.pair u v) = .pair (mapAtom fV fN u) (mapAtom fV fN v) := by simp [mapAtom]
@[simp] theorem mapAtom_senc (fV fN : ℕ → ℕ) (u v : Term ℕ ℕ ℕ) :
    mapAtom fV fN (.senc u v) = .senc (mapAtom fV fN u) (mapAtom fV fN v) := by simp [mapAtom]
@[simp] theorem mapAtom_aenc (fV fN : ℕ → ℕ) (u : Term ℕ ℕ ℕ) (k : ℕ) :
    mapAtom fV fN (.aenc u k) = .aenc (mapAtom fV fN u) (fN k) := by simp [mapAtom]
@[simp] theorem mapAtom_xor (fV fN : ℕ → ℕ) (ts : List (Term ℕ ℕ ℕ)) :
    mapAtom fV fN (.xor ts) = .xor (ts.map (mapAtom fV fN)) := by
  simp [mapAtom, mapAtomList_eq_map]

@[simp] theorem ctorTag_mapAtom (fV fN : ℕ → ℕ) (t : Term ℕ ℕ ℕ) :
    (mapAtom fV fN t).ctorTag = t.ctorTag := by
  cases t <;> rfl

@[simp] theorem isStandard_mapAtom (fV fN : ℕ → ℕ) (t : Term ℕ ℕ ℕ) :
    (mapAtom fV fN t).IsStandard ↔ t.IsStandard := by
  cases t <;> simp

mutual
  /-- Predicate that every variable in `t` lies in `Vset` and every name/key in `t` lies in
  `Nset`. -/
  def AtomsIn (Vset Nset : Finset ℕ) : Term ℕ ℕ ℕ → Prop
    | .var x => x ∈ Vset
    | .name a => a ∈ Nset
    | .pk k => k ∈ Nset
    | .pair u v => AtomsIn Vset Nset u ∧ AtomsIn Vset Nset v
    | .senc u v => AtomsIn Vset Nset u ∧ AtomsIn Vset Nset v
    | .aenc u k => AtomsIn Vset Nset u ∧ k ∈ Nset
    | .xor ts => AtomsInList Vset Nset ts

  /-- List counterpart of `AtomsIn`. -/
  def AtomsInList (Vset Nset : Finset ℕ) : List (Term ℕ ℕ ℕ) → Prop
    | [] => True
    | t :: ts => AtomsIn Vset Nset t ∧ AtomsInList Vset Nset ts
end

theorem atomsInList_iff (Vset Nset : Finset ℕ) (ts : List (Term ℕ ℕ ℕ)) :
    AtomsInList Vset Nset ts ↔ ∀ u ∈ ts, AtomsIn Vset Nset u := by
  induction ts with
  | nil => simp [AtomsInList]
  | cons a as ih =>
    simp only [AtomsInList, ih, List.mem_cons]
    exact ⟨fun ⟨ha, has⟩ u hu => hu.elim (fun h => h ▸ ha) (has u),
      fun h => ⟨h a (Or.inl rfl), fun u hu => h u (Or.inr hu)⟩⟩

@[simp] theorem atomsIn_var (Vset Nset : Finset ℕ) (x : ℕ) :
    AtomsIn Vset Nset (.var x) ↔ x ∈ Vset := Iff.rfl
@[simp] theorem atomsIn_name (Vset Nset : Finset ℕ) (a : ℕ) :
    AtomsIn Vset Nset (.name a) ↔ a ∈ Nset := Iff.rfl
@[simp] theorem atomsIn_pk (Vset Nset : Finset ℕ) (k : ℕ) :
    AtomsIn Vset Nset (.pk k) ↔ k ∈ Nset := Iff.rfl
@[simp] theorem atomsIn_pair (Vset Nset : Finset ℕ) (u v : Term ℕ ℕ ℕ) :
    AtomsIn Vset Nset (.pair u v) ↔ AtomsIn Vset Nset u ∧ AtomsIn Vset Nset v := Iff.rfl
@[simp] theorem atomsIn_senc (Vset Nset : Finset ℕ) (u v : Term ℕ ℕ ℕ) :
    AtomsIn Vset Nset (.senc u v) ↔ AtomsIn Vset Nset u ∧ AtomsIn Vset Nset v := Iff.rfl
@[simp] theorem atomsIn_aenc (Vset Nset : Finset ℕ) (u : Term ℕ ℕ ℕ) (k : ℕ) :
    AtomsIn Vset Nset (.aenc u k) ↔ AtomsIn Vset Nset u ∧ k ∈ Nset := Iff.rfl
@[simp] theorem atomsIn_xor (Vset Nset : Finset ℕ) (ts : List (Term ℕ ℕ ℕ)) :
    AtomsIn Vset Nset (.xor ts) ↔ ∀ u ∈ ts, AtomsIn Vset Nset u :=
  atomsInList_iff Vset Nset ts

theorem atomsIn_iff_subterms (Vset Nset : Finset ℕ) (t : Term ℕ ℕ ℕ) :
    AtomsIn Vset Nset t ↔
      (∀ x, Term.var x ∈ Term.subterms (Function.Embedding.refl ℕ) t → x ∈ Vset) ∧
      (∀ a, Term.name a ∈ Term.subterms (Function.Embedding.refl ℕ) t → a ∈ Nset) := by
  let idE := Function.Embedding.refl ℕ
  suffices h : ∀ n (t : Term ℕ ℕ ℕ), t.treeSize ≤ n →
      (AtomsIn Vset Nset t ↔
        (∀ x, Term.var x ∈ Term.subterms idE t → x ∈ Vset) ∧
        (∀ a, Term.name a ∈ Term.subterms idE t → a ∈ Nset)) from
    h t.treeSize t le_rfl
  intro n
  induction n with
  | zero => intro t hsz; exact absurd (Term.treeSize_pos t) (by omega)
  | succ n ih =>
    intro t hsz
    cases t with
    | var x => simp [Term.subterms_var]
    | name a => simp [Term.subterms_name]
    | pk k => simp [Term.subterms_pk, idE]
    | pair u v =>
      simp only [Term.treeSize_pair] at hsz
      rw [atomsIn_pair, ih u (by omega), ih v (by omega)]
      simp only [Term.subterms_pair, Finset.mem_insert, Finset.mem_union, reduceCtorEq, false_or]
      constructor
      · rintro ⟨⟨huV, huN⟩, ⟨hvV, hvN⟩⟩
        exact ⟨fun x hx => hx.elim (huV x) (hvV x), fun a ha => ha.elim (huN a) (hvN a)⟩
      · rintro ⟨hV, hN⟩
        exact ⟨⟨fun x hx => hV x (Or.inl hx), fun a ha => hN a (Or.inl ha)⟩,
          ⟨fun x hx => hV x (Or.inr hx), fun a ha => hN a (Or.inr ha)⟩⟩
    | senc u v =>
      simp only [Term.treeSize_senc] at hsz
      rw [atomsIn_senc, ih u (by omega), ih v (by omega)]
      simp only [Term.subterms_senc, Finset.mem_insert, Finset.mem_union, reduceCtorEq, false_or]
      constructor
      · rintro ⟨⟨huV, huN⟩, ⟨hvV, hvN⟩⟩
        exact ⟨fun x hx => hx.elim (huV x) (hvV x), fun a ha => ha.elim (huN a) (hvN a)⟩
      · rintro ⟨hV, hN⟩
        exact ⟨⟨fun x hx => hV x (Or.inl hx), fun a ha => hN a (Or.inl ha)⟩,
          ⟨fun x hx => hV x (Or.inr hx), fun a ha => hN a (Or.inr ha)⟩⟩
    | aenc u k =>
      simp only [Term.treeSize_aenc] at hsz
      rw [atomsIn_aenc, ih u (by omega)]
      simp only [Term.subterms_aenc, Finset.mem_insert, reduceCtorEq, false_or, Term.name.injEq,
        idE, Function.Embedding.refl_apply]
      constructor
      · rintro ⟨⟨huV, huN⟩, hk⟩
        exact ⟨huV, fun a ha => ha.elim (fun h => h ▸ hk) (huN a)⟩
      · rintro ⟨hV, hN⟩
        exact ⟨⟨hV, fun a ha => hN a (Or.inr ha)⟩, hN k (Or.inl rfl)⟩
    | xor ts =>
      rw [atomsIn_xor, Term.subterms_xor_eq]
      have hfac : ∀ u ∈ ts, ∀ w, w ∈ u.factors → w ∈ (Term.xor ts).factors := by
        intro u hu w hw
        rw [Term.factors_xor]
        clear hsz
        induction ts with
        | nil => cases hu
        | cons a as iha =>
          rw [Term.factorsList_cons, Multiset.mem_add]
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact Or.inl hw
          · exact Or.inr (iha hu')
      have hfac_rev : ∀ w, w ∈ (Term.xor ts).factors → ∃ u ∈ ts, w ∈ u.factors := by
        rw [Term.factors_xor]
        clear hsz hfac
        induction ts with
        | nil => intro w hw; simp at hw
        | cons a as iha =>
          intro w hw
          rw [Term.factorsList_cons, Multiset.mem_add] at hw
          rcases hw with h1 | h2
          · exact ⟨a, List.mem_cons_self, h1⟩
          · rcases iha w h2 with ⟨u, hu, hwu⟩
            exact ⟨u, List.mem_cons_of_mem a hu, hwu⟩
      have hsub_u : ∀ u ∈ ts,
          (∀ x, Term.var x ∈ Term.subterms idE u →
            ∃ w ∈ u.factors, Term.var x ∈ Term.subterms idE w) ∧
          (∀ a, Term.name a ∈ Term.subterms idE u →
            ∃ w ∈ u.factors, Term.name a ∈ Term.subterms idE w) := by
        intro u _
        cases u with
        | xor ls =>
          constructor
          · intro x hx
            rw [Term.subterms_xor_eq, Finset.mem_insert, Finset.mem_biUnion] at hx
            rcases hx with h0 | ⟨w, hw, hxw⟩
            · cases h0
            · exact ⟨w, Multiset.mem_toFinset.mp hw, hxw⟩
          · intro a ha
            rw [Term.subterms_xor_eq, Finset.mem_insert, Finset.mem_biUnion] at ha
            rcases ha with h0 | ⟨w, hw, haw⟩
            · cases h0
            · exact ⟨w, Multiset.mem_toFinset.mp hw, haw⟩
        | var _ | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ =>
          exact ⟨fun x hx => ⟨_, by simp, hx⟩, fun a ha => ⟨_, by simp, ha⟩⟩
      constructor
      · intro hall
        refine ⟨fun x hx => ?_, fun a ha => ?_⟩
        · rw [Finset.mem_insert, Finset.mem_biUnion] at hx
          rcases hx with h0 | ⟨w, hw, hxw⟩
          · cases h0
          · rcases hfac_rev w (Multiset.mem_toFinset.mp hw) with ⟨u, hu, hwu⟩
            have hlt := Term.treeSize_lt_xor hu
            exact ((ih u (by omega)).mp (hall u hu)).1 x
              (Term.subterms_subset_of_mem_subterms (Term.factor_mem_subterms hwu) hxw)
        · rw [Finset.mem_insert, Finset.mem_biUnion] at ha
          rcases ha with h0 | ⟨w, hw, haw⟩
          · cases h0
          · rcases hfac_rev w (Multiset.mem_toFinset.mp hw) with ⟨u, hu, hwu⟩
            have hlt := Term.treeSize_lt_xor hu
            exact ((ih u (by omega)).mp (hall u hu)).2 a
              (Term.subterms_subset_of_mem_subterms (Term.factor_mem_subterms hwu) haw)
      · rintro ⟨hV, hN⟩ u hu
        have hlt := Term.treeSize_lt_xor hu
        rw [ih u (by omega)]
        refine ⟨fun x hx => ?_, fun a ha => ?_⟩
        · rcases (hsub_u u hu).1 x hx with ⟨w, hwu, hxw⟩
          exact hV x (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨w, Multiset.mem_toFinset.mpr (hfac u hu w hwu), hxw⟩))
        · rcases (hsub_u u hu).2 a ha with ⟨w, hwu, haw⟩
          exact hN a (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨w, Multiset.mem_toFinset.mpr (hfac u hu w hwu), haw⟩))

theorem atomsIn_mono {V₁ V₂ N₁ N₂ : Finset ℕ} {t : Term ℕ ℕ ℕ}
    (hV : V₁ ⊆ V₂) (hN : N₁ ⊆ N₂) (ht : AtomsIn V₁ N₁ t) : AtomsIn V₂ N₂ t := by
  rw [atomsIn_iff_subterms] at ht ⊢
  exact ⟨fun x hx => hV (ht.1 x hx), fun a ha => hN (ht.2 a ha)⟩

theorem atomsIn_of_mem_subterms {Vset Nset : Finset ℕ} {t u : Term ℕ ℕ ℕ}
    (ht : AtomsIn Vset Nset t) (hu : u ∈ Term.subterms (Function.Embedding.refl ℕ) t) :
    AtomsIn Vset Nset u := by
  rw [atomsIn_iff_subterms] at ht ⊢
  exact ⟨fun x hx => ht.1 x (Term.subterms_subset_of_mem_subterms hu hx),
    fun a ha => ht.2 a (Term.subterms_subset_of_mem_subterms hu ha)⟩

private theorem term_treeSize_ind {P : Term ℕ ℕ ℕ → Prop}
    (hstep : ∀ n, (∀ u, u.treeSize ≤ n → P u) → ∀ t, t.treeSize ≤ n + 1 → P t) :
    ∀ t, P t := by
  have h : ∀ n (t : Term ℕ ℕ ℕ), t.treeSize ≤ n → P t := by
    intro n
    induction n with
    | zero => intro t hsz; exact absurd (Term.treeSize_pos t) (by omega)
    | succ n ih => exact hstep n ih
  exact fun t => h t.treeSize t le_rfl

theorem atomsIn_mapAtom {fV fN : ℕ → ℕ} {Vset Nset V' N' : Finset ℕ}
    (hV : ∀ x ∈ Vset, fV x ∈ V') (hN : ∀ a ∈ Nset, fN a ∈ N') :
    ∀ {t : Term ℕ ℕ ℕ}, AtomsIn Vset Nset t → AtomsIn V' N' (mapAtom fV fN t) := by
  intro t
  refine term_treeSize_ind (P := fun t => AtomsIn Vset Nset t → AtomsIn V' N' (mapAtom fV fN t))
    (fun n ih t hsz ht => ?_) t
  cases t with
  | var x => exact hV x ht
  | name a => exact hN a ht
  | pk k => exact hN k ht
  | pair u v =>
    simp only [Term.treeSize_pair] at hsz
    exact ⟨ih u (by omega) ht.1, ih v (by omega) ht.2⟩
  | senc u v =>
    simp only [Term.treeSize_senc] at hsz
    exact ⟨ih u (by omega) ht.1, ih v (by omega) ht.2⟩
  | aenc u k =>
    simp only [Term.treeSize_aenc] at hsz
    exact ⟨ih u (by omega) ht.1, hN k ht.2⟩
  | xor ts =>
    rw [mapAtom_xor, atomsIn_xor]
    intro w hw
    rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
    have hlt := Term.treeSize_lt_xor hu
    exact ih u (by omega) ((atomsIn_xor Vset Nset ts).mp ht u hu)

theorem mapAtom_eq_self_of_atomsIn {fV fN : ℕ → ℕ} {Vset Nset : Finset ℕ}
    (hV : ∀ x ∈ Vset, fV x = x) (hN : ∀ a ∈ Nset, fN a = a) :
    ∀ {t : Term ℕ ℕ ℕ}, AtomsIn Vset Nset t → mapAtom fV fN t = t := by
  intro t
  refine term_treeSize_ind (P := fun t => AtomsIn Vset Nset t → mapAtom fV fN t = t)
    (fun n ih t hsz ht => ?_) t
  cases t with
  | var x => simp [hV x ht]
  | name a => simp [hN a ht]
  | pk k => simp [hN k ht]
  | pair u v =>
    simp only [Term.treeSize_pair] at hsz
    simp [ih u (by omega) ht.1, ih v (by omega) ht.2]
  | senc u v =>
    simp only [Term.treeSize_senc] at hsz
    simp [ih u (by omega) ht.1, ih v (by omega) ht.2]
  | aenc u k =>
    simp only [Term.treeSize_aenc] at hsz
    simp [ih u (by omega) ht.1, hN k ht.2]
  | xor ts =>
    rw [mapAtom_xor]
    congr 1
    have hmap : ∀ l : List (Term ℕ ℕ ℕ), (∀ u ∈ l, u.treeSize ≤ n ∧ AtomsIn Vset Nset u) →
        l.map (mapAtom fV fN) = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a as iha =>
        have ha := hl a List.mem_cons_self
        simp [ih a ha.1 ha.2, iha (fun u hu => hl u (List.mem_cons_of_mem a hu))]
    exact hmap ts (fun u hu =>
      ⟨by have := Term.treeSize_lt_xor hu; omega, (atomsIn_xor Vset Nset ts).mp ht u hu⟩)

theorem vars_mapAtom (fV fN : ℕ → ℕ) (t : Term ℕ ℕ ℕ) :
    (mapAtom fV fN t).vars = t.vars.image fV := by
  suffices h : ∀ n (t : Term ℕ ℕ ℕ), t.treeSize ≤ n → (mapAtom fV fN t).vars = t.vars.image fV from
    h t.treeSize t le_rfl
  intro n
  induction n with
  | zero => intro t hsz; exact absurd (Term.treeSize_pos t) (by omega)
  | succ n ih =>
    intro t hsz
    cases t with
    | var x => simp
    | name a => simp
    | pk k => simp
    | pair u v =>
      simp only [Term.treeSize_pair] at hsz
      simp [ih u (by omega), ih v (by omega), Finset.image_union]
    | senc u v =>
      simp only [Term.treeSize_senc] at hsz
      simp [ih u (by omega), ih v (by omega), Finset.image_union]
    | aenc u k =>
      simp only [Term.treeSize_aenc] at hsz
      simp [ih u (by omega)]
    | xor ts =>
      rw [mapAtom_xor]
      have hlist : ∀ l : List (Term ℕ ℕ ℕ), (∀ u ∈ l, u.treeSize ≤ n) →
          (Term.xor (l.map (mapAtom fV fN))).vars = (Term.xor l).vars.image fV := by
        intro l hl
        induction l with
        | nil => simp [Term.vars_xor_nil]
        | cons a as iha =>
          rw [List.map_cons, Term.vars_xor_cons, Term.vars_xor_cons, Finset.image_union,
            ih a (hl a List.mem_cons_self), iha (fun u hu => hl u (List.mem_cons_of_mem a hu))]
      exact hlist ts (fun u hu => by have := Term.treeSize_lt_xor hu; omega)

/-- Order-preserving atom maps preserve `Term`'s strict linear order on `AtomsIn Vset Nset`. -/
theorem mapAtom_lt_iff_of_strictMono {fV fN : ℕ → ℕ} {Vset Nset : Finset ℕ}
    (hfV : ∀ x ∈ Vset, ∀ y ∈ Vset, x < y → fV x < fV y)
    (hfN : ∀ a ∈ Nset, ∀ b ∈ Nset, a < b → fN a < fN b) :
    ∀ {t₁ t₂ : Term ℕ ℕ ℕ}, AtomsIn Vset Nset t₁ → AtomsIn Vset Nset t₂ →
      (mapAtom fV fN t₁ < mapAtom fV fN t₂ ↔ t₁ < t₂) := by
  have hV_iff : ∀ x ∈ Vset, ∀ y ∈ Vset, fV x < fV y ↔ x < y := fun x hx y hy => by
    constructor
    · intro hlt
      rcases lt_trichotomy x y with h | rfl | h
      · exact h
      · exact absurd hlt (lt_irrefl _)
      · exact absurd (lt_trans hlt (hfV y hy x hx h)) (lt_irrefl _)
    · exact hfV x hx y hy
  have hN_iff : ∀ a ∈ Nset, ∀ b ∈ Nset, fN a < fN b ↔ a < b := fun a ha b hb => by
    constructor
    · intro hlt
      rcases lt_trichotomy a b with h | rfl | h
      · exact h
      · exact absurd hlt (lt_irrefl _)
      · exact absurd (lt_trans hlt (hfN b hb a ha h)) (lt_irrefl _)
    · exact hfN a ha b hb
  suffices h : ∀ n (t₁ t₂ : Term ℕ ℕ ℕ), t₁.treeSize + t₂.treeSize ≤ n →
      AtomsIn Vset Nset t₁ → AtomsIn Vset Nset t₂ →
      (mapAtom fV fN t₁ < mapAtom fV fN t₂ ↔ t₁ < t₂) ∧
      (mapAtom fV fN t₁ = mapAtom fV fN t₂ ↔ t₁ = t₂) from
    fun {t₁ t₂} h1 h2 => (h (t₁.treeSize + t₂.treeSize) t₁ t₂ le_rfl h1 h2).1
  intro n
  induction n with
  | zero => intro t₁ _ hsz; have := Term.treeSize_pos t₁; omega
  | succ n ih =>
    have hlt_step : ∀ a b : Term ℕ ℕ ℕ, a.treeSize + b.treeSize ≤ n + 1 →
        AtomsIn Vset Nset a → AtomsIn Vset Nset b →
        (mapAtom fV fN a < mapAtom fV fN b ↔ a < b) := by
      intro t₁ t₂ hsz h1 h2
      by_cases htag : t₁.ctorTag ≠ t₂.ctorTag
      · have htag' : (mapAtom fV fN t₁).ctorTag ≠ (mapAtom fV fN t₂).ctorTag := by
          simpa using htag
        rw [Term.lt_iff_ctorTag_lt htag', Term.lt_iff_ctorTag_lt htag, ctorTag_mapAtom,
          ctorTag_mapAtom]
      · push Not at htag
        cases t₁ <;> cases t₂ <;>
          simp only [ctorTag_var, ctorTag_name, ctorTag_pk, ctorTag_pair, ctorTag_senc,
            ctorTag_aenc, ctorTag_xor] at htag <;>
          (try exact absurd htag (by decide))
        · simp [hV_iff _ h1 _ h2]
        · simp [hN_iff _ h1 _ h2]
        · simp [hN_iff _ h1 _ h2]
        · simp only [Term.treeSize_pair] at hsz
          simp only [mapAtom_pair, Term.pair_lt_pair_iff]
          rw [(ih _ _ (by omega) h1.1 h2.1).1, (ih _ _ (by omega) h1.1 h2.1).2,
            (ih _ _ (by omega) h1.2 h2.2).1]
        · simp only [Term.treeSize_senc] at hsz
          simp only [mapAtom_senc, Term.senc_lt_senc_iff]
          rw [(ih _ _ (by omega) h1.1 h2.1).1, (ih _ _ (by omega) h1.1 h2.1).2,
            (ih _ _ (by omega) h1.2 h2.2).1]
        · simp only [Term.treeSize_aenc] at hsz
          simp only [mapAtom_aenc, Term.aenc_lt_aenc_iff]
          rw [(ih _ _ (by omega) h1.1 h2.1).1, (ih _ _ (by omega) h1.1 h2.1).2,
            hN_iff _ h1.2 _ h2.2]
        · rename_i ls₁ ls₂
          rw [mapAtom_xor, mapAtom_xor, Term.xor_lt_xor_iff, Term.xor_lt_xor_iff]
          have hlex : ∀ l₁ l₂ : List (Term ℕ ℕ ℕ),
              (∀ u ∈ l₁, ∀ v ∈ l₂, u.treeSize + v.treeSize ≤ n) →
              (∀ u ∈ l₁, AtomsIn Vset Nset u) → (∀ v ∈ l₂, AtomsIn Vset Nset v) →
              (List.Lex (· < ·) (l₁.map (mapAtom fV fN)) (l₂.map (mapAtom fV fN)) ↔
                List.Lex (· < ·) l₁ l₂) := by
            intro l₁
            induction l₁ with
            | nil =>
              intro l₂ _ _ _
              cases l₂ <;> simp
            | cons a as iha =>
              intro l₂ hszl hl1 hl2
              cases l₂ with
              | nil => simp
              | cons b bs =>
                simp only [List.map_cons]
                have hsz_ab := hszl a List.mem_cons_self b List.mem_cons_self
                have ha := hl1 a List.mem_cons_self
                have hb := hl2 b List.mem_cons_self
                have hlt_ab := (ih a b hsz_ab ha hb).1
                have heq_ab := (ih a b hsz_ab ha hb).2
                have htail := iha bs
                  (fun u hu v hv => hszl u (List.mem_cons_of_mem a hu) v
                    (List.mem_cons_of_mem b hv))
                  (fun u hu => hl1 u (List.mem_cons_of_mem a hu))
                  (fun v hv => hl2 v (List.mem_cons_of_mem b hv))
                constructor
                · intro h
                  have hcons : ∀ {x y : Term ℕ ℕ ℕ} {xs ys},
                      List.Lex (· < ·) (x :: xs) (y :: ys) →
                      x < y ∨ (x = y ∧ List.Lex (· < ·) xs ys) := by
                    rintro _ _ _ _ (_ | _)
                    · exact Or.inl ‹_›
                    · exact Or.inr ⟨rfl, ‹_›⟩
                  rcases hcons h with hlt | ⟨heq, hrest⟩
                  · exact .rel (hlt_ab.mp hlt)
                  · have hab : a = b := heq_ab.mp heq
                    subst hab
                    exact .cons (htail.mp hrest)
                · intro h
                  cases h with
                  | rel hlt => exact .rel (hlt_ab.mpr hlt)
                  | cons hrest => exact .cons (htail.mpr hrest)
          refine hlex ls₁ ls₂ (fun u hu v hv => ?_) ((atomsIn_xor _ _ _).mp h1)
            ((atomsIn_xor _ _ _).mp h2)
          have h1lt := Term.treeSize_lt_xor hu
          have h2lt := Term.treeSize_lt_xor hv
          omega
    intro t₁ t₂ hsz h1 h2
    refine ⟨hlt_step t₁ t₂ hsz h1 h2, ?_⟩
    constructor
    · intro heq
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · exact absurd ((hlt_step t₁ t₂ hsz h1 h2).mpr hlt) (by rw [heq]; exact lt_irrefl _)
      · rfl
      · exact absurd ((hlt_step t₂ t₁ (by omega) h2 h1).mpr hgt) (by rw [heq]; exact lt_irrefl _)
    · rintro rfl; rfl

theorem mapAtom_injective_on {fV fN : ℕ → ℕ} {Vset Nset : Finset ℕ}
    (hfV : ∀ x ∈ Vset, ∀ y ∈ Vset, x < y → fV x < fV y)
    (hfN : ∀ a ∈ Nset, ∀ b ∈ Nset, a < b → fN a < fN b)
    {t₁ t₂ : Term ℕ ℕ ℕ} (h1 : AtomsIn Vset Nset t₁) (h2 : AtomsIn Vset Nset t₂)
    (heq : mapAtom fV fN t₁ = mapAtom fV fN t₂) : t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact absurd ((mapAtom_lt_iff_of_strictMono hfV hfN h1 h2).mpr hlt)
      (by rw [heq]; exact lt_irrefl _)
  · rfl
  · exact absurd ((mapAtom_lt_iff_of_strictMono hfV hfN h2 h1).mpr hgt)
      (by rw [heq]; exact lt_irrefl _)

theorem isNormalized_mapAtom {fV fN : ℕ → ℕ} {Vset Nset : Finset ℕ}
    (hfV : ∀ x ∈ Vset, ∀ y ∈ Vset, x < y → fV x < fV y)
    (hfN : ∀ a ∈ Nset, ∀ b ∈ Nset, a < b → fN a < fN b)
    (h0N : 0 ∈ Nset) (hfN0 : fN 0 = 0) :
    ∀ {t : Term ℕ ℕ ℕ}, AtomsIn Vset Nset t → Term.IsNormalized 0 t →
      Term.IsNormalized 0 (mapAtom fV fN t) := by
  suffices h : ∀ n (t : Term ℕ ℕ ℕ), t.treeSize ≤ n → AtomsIn Vset Nset t →
      Term.IsNormalized 0 t → Term.IsNormalized 0 (mapAtom fV fN t) from
    fun {t} ha hn => h t.treeSize t le_rfl ha hn
  intro n
  induction n with
  | zero => intro t hsz; exact absurd (Term.treeSize_pos t) (by omega)
  | succ n ih =>
    intro t hsz ha hn
    cases t with
    | var x => exact Term.isNormalized_var 0 _
    | name a => exact Term.isNormalized_name 0 _
    | pk k => exact Term.isNormalized_pk 0 _
    | pair u v =>
      simp only [Term.treeSize_pair] at hsz
      have hn1 : Term.IsNormalized 0 u := by
        have := hn.nf_eq; rw [Term.nf_pair] at this; exact (Term.pair.injEq .. ▸ this).1
      have hn2 : Term.IsNormalized 0 v := by
        have := hn.nf_eq; rw [Term.nf_pair] at this; exact (Term.pair.injEq .. ▸ this).2
      change Term.nf 0 _ = _
      rw [mapAtom_pair, Term.nf_pair, (ih u (by omega) ha.1 hn1).nf_eq,
        (ih v (by omega) ha.2 hn2).nf_eq]
    | senc u v =>
      simp only [Term.treeSize_senc] at hsz
      have hn1 : Term.IsNormalized 0 u := by
        have := hn.nf_eq; rw [Term.nf_senc] at this; exact (Term.senc.injEq .. ▸ this).1
      have hn2 : Term.IsNormalized 0 v := by
        have := hn.nf_eq; rw [Term.nf_senc] at this; exact (Term.senc.injEq .. ▸ this).2
      change Term.nf 0 _ = _
      rw [mapAtom_senc, Term.nf_senc, (ih u (by omega) ha.1 hn1).nf_eq,
        (ih v (by omega) ha.2 hn2).nf_eq]
    | aenc u k =>
      simp only [Term.treeSize_aenc] at hsz
      have hn1 : Term.IsNormalized 0 u := by
        have := hn.nf_eq; rw [Term.nf_aenc] at this; exact (Term.aenc.injEq .. ▸ this).1
      change Term.nf 0 _ = _
      rw [mapAtom_aenc, Term.nf_aenc, (ih u (by omega) ha.1 hn1).nf_eq]
    | xor ts =>
      rw [mapAtom_xor]
      have hsp := Term.isNormalized_xor_spec hn
      have hpw := Term.isNormalized_xor_pairwise hn
      have hats := (atomsIn_xor Vset Nset ts).mp ha
      refine Term.isNormalized_xor_of_pairwise (by simpa using hsp.1) ?_ ?_
      · rw [List.pairwise_map]
        refine hpw.imp_of_mem (fun {a b} ha_m hb_m hlt => ?_)
        exact (mapAtom_lt_iff_of_strictMono hfV hfN (hats a ha_m) (hats b hb_m)).mpr hlt
      · intro w hw
        rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
        have husp := hsp.2.2.1 u hu
        have hlt := Term.treeSize_lt_xor hu
        refine ⟨(isStandard_mapAtom fV fN u).mpr husp.1, ?_, ih u (by omega) (hats u hu) husp.2.2⟩
        intro hz
        have h0eq : mapAtom fV fN (.name 0) = .name 0 := by simp [hfN0]
        exact husp.2.1 (mapAtom_injective_on hfV hfN (hats u hu) h0N (hz.trans h0eq.symm))

theorem atomsIn_nf {Vset Nset : Finset ℕ} (h0N : 0 ∈ Nset) :
    ∀ {t : Term ℕ ℕ ℕ}, AtomsIn Vset Nset t → AtomsIn Vset Nset (Term.nf 0 t) := by
  intro t ht
  rw [atomsIn_iff_subterms] at ht ⊢
  refine ⟨fun x hx => ?_, fun a ha => ?_⟩
  · have hxv : x ∈ (Term.nf 0 t).vars :=
      Term.vars_subset_of_mem_subterms hx (by simp)
    exact ht.1 x (Term.var_mem_subterms_of_mem_vars (Term.vars_nf_subset 0 t hxv))
  · suffices hnf : ∀ n (u : Term ℕ ℕ ℕ), u.treeSize ≤ n →
        AtomsIn Vset Nset u → AtomsIn Vset Nset (Term.nf 0 u) by
      exact ((atomsIn_iff_subterms Vset Nset _).mp (hnf t.treeSize t le_rfl
        ((atomsIn_iff_subterms Vset Nset t).mpr ht))).2 a ha
    intro n
    induction n with
    | zero => intro u hsz; exact absurd (Term.treeSize_pos u) (by omega)
    | succ n ih =>
      intro u hsz hu
      cases u with
      | var _ => simpa using hu
      | name _ => simpa using hu
      | pk _ => simpa using hu
      | pair u₁ u₂ =>
        simp only [Term.treeSize_pair] at hsz
        rw [Term.nf_pair]
        exact ⟨ih u₁ (by omega) hu.1, ih u₂ (by omega) hu.2⟩
      | senc u₁ u₂ =>
        simp only [Term.treeSize_senc] at hsz
        rw [Term.nf_senc]
        exact ⟨ih u₁ (by omega) hu.1, ih u₂ (by omega) hu.2⟩
      | aenc u₁ k =>
        simp only [Term.treeSize_aenc] at hsz
        rw [Term.nf_aenc]
        exact ⟨ih u₁ (by omega) hu.1, hu.2⟩
      | xor ts =>
        have hsf : ∀ w ∈ Term.stdFactors 0 (Term.nf 0 (.xor ts)), AtomsIn Vset Nset w := by
          intro w hw
          rw [Term.stdFactors_nf_xor] at hw
          have hmem : ∀ l : List (Term ℕ ℕ ℕ), (∀ v ∈ l, v.treeSize ≤ n ∧ AtomsIn Vset Nset v) →
              ∀ s ∈ Term.nfXorSet 0 l, AtomsIn Vset Nset s := by
            intro l hl s hs
            induction l with
            | nil => simp at hs
            | cons b bs ihb =>
              rw [Term.nfXorSet_cons, Finset.mem_symmDiff] at hs
              rcases hs with ⟨hb, _⟩ | ⟨hbs, _⟩
              · have hbn := ih b (hl b List.mem_cons_self).1 (hl b List.mem_cons_self).2
                have hnz : Term.nf 0 b ≠ .name 0 := fun hz => by
                  rw [hz, Term.stdFactors_name_zero] at hb; exact Finset.notMem_empty _ hb
                exact atomsIn_of_mem_subterms hbn (Term.factor_mem_subterms
                  ((Term.mem_factors_iff_mem_stdFactors (Term.isNormalized_nf 0 b) hnz).mpr hb))
              · exact ihb (fun v hv => hl v (List.mem_cons_of_mem b hv)) hbs
          exact hmem ts (fun v hv =>
            ⟨by have := Term.treeSize_lt_xor hv; omega, (atomsIn_xor _ _ _).mp hu v hv⟩) w hw
        cases hne : Term.nf 0 (.xor ts) with
        | name a =>
          by_cases ha0 : a = 0
          · subst ha0; exact h0N
          · exact hsf (.name a) (by
              rw [hne, Term.stdFactors_of_standard_ne_zero (t := .name a) trivial (by simp [ha0])]
              exact Finset.mem_singleton_self _)
        | var x =>
          exact hsf (.var x) (by
            rw [hne, Term.stdFactors_of_standard_ne_zero (t := .var x) trivial (by simp)]
            exact Finset.mem_singleton_self _)
        | pk k =>
          exact hsf (.pk k) (by
            rw [hne, Term.stdFactors_of_standard_ne_zero (t := .pk k) trivial (by simp)]
            exact Finset.mem_singleton_self _)
        | pair u₁ u₂ =>
          exact hsf (.pair u₁ u₂) (by
            rw [hne, Term.stdFactors_of_standard_ne_zero (t := .pair u₁ u₂) trivial (by simp)]
            exact Finset.mem_singleton_self _)
        | senc u₁ u₂ =>
          exact hsf (.senc u₁ u₂) (by
            rw [hne, Term.stdFactors_of_standard_ne_zero (t := .senc u₁ u₂) trivial (by simp)]
            exact Finset.mem_singleton_self _)
        | aenc u₁ k =>
          exact hsf (.aenc u₁ k) (by
            rw [hne, Term.stdFactors_of_standard_ne_zero (t := .aenc u₁ k) trivial (by simp)]
            exact Finset.mem_singleton_self _)
        | xor ls =>
          have hsp := Term.isNormalized_xor_spec (hne ▸ Term.isNormalized_nf 0 (.xor ts))
          rw [atomsIn_xor]
          intro w hw
          exact hsf w (by rw [hne, hsp.2.2.2]; exact List.mem_toFinset.mpr hw)

theorem mapAtom_nf {fV fN : ℕ → ℕ} {Vset Nset : Finset ℕ}
    (hfV : ∀ x ∈ Vset, ∀ y ∈ Vset, x < y → fV x < fV y)
    (hfN : ∀ a ∈ Nset, ∀ b ∈ Nset, a < b → fN a < fN b)
    (h0N : 0 ∈ Nset) (hfN0 : fN 0 = 0) :
    ∀ {t : Term ℕ ℕ ℕ}, AtomsIn Vset Nset t →
      mapAtom fV fN (Term.nf 0 t) = Term.nf 0 (mapAtom fV fN t) := by
  suffices h : ∀ n (t : Term ℕ ℕ ℕ), t.treeSize ≤ n → AtomsIn Vset Nset t →
      mapAtom fV fN (Term.nf 0 t) = Term.nf 0 (mapAtom fV fN t) from
    fun {t} ht => h t.treeSize t le_rfl ht
  intro n
  induction n with
  | zero => intro t hsz; exact absurd (Term.treeSize_pos t) (by omega)
  | succ n ih =>
    intro t hsz ht
    cases t with
    | var _ => simp
    | name _ => simp
    | pk _ => simp
    | pair u v =>
      simp only [Term.treeSize_pair] at hsz
      simp [ih u (by omega) ht.1, ih v (by omega) ht.2]
    | senc u v =>
      simp only [Term.treeSize_senc] at hsz
      simp [ih u (by omega) ht.1, ih v (by omega) ht.2]
    | aenc u k =>
      simp only [Term.treeSize_aenc] at hsz
      simp [ih u (by omega) ht.1]
    | xor ts =>
      have hnormL : Term.IsNormalized 0 (mapAtom fV fN (Term.nf 0 (.xor ts))) :=
        isNormalized_mapAtom hfV hfN h0N hfN0 (atomsIn_nf h0N ht) (Term.isNormalized_nf 0 _)
      rw [← hnormL.nf_eq, Term.nf_eq_iff_stdFactors_eq, hnormL.nf_eq, mapAtom_xor,
        Term.stdFactors_nf_xor]
      have hsf_map : ∀ {w : Term ℕ ℕ ℕ}, AtomsIn Vset Nset w → Term.IsNormalized 0 w →
          Term.stdFactors 0 (mapAtom fV fN w) = (Term.stdFactors 0 w).image (mapAtom fV fN) := by
        intro w hwa hwn
        cases w with
        | name a =>
          by_cases ha0 : a = 0
          · subst ha0; simp [hfN0]
          · have hnz : fN a ≠ 0 := fun h => ha0 (by
              have := mapAtom_injective_on hfV hfN (t₁ := .name a) (t₂ := .name 0) hwa h0N
                (by simp [h, hfN0])
              simpa using this)
            rw [mapAtom_name,
              Term.stdFactors_of_standard_ne_zero (t := .name (fN a)) trivial (by simp [hnz]),
              Term.stdFactors_of_standard_ne_zero (t := .name a) trivial (by simp [ha0])]
            simp
        | var x =>
          rw [mapAtom_var,
            Term.stdFactors_of_standard_ne_zero (t := .var (fV x)) trivial (by simp),
            Term.stdFactors_of_standard_ne_zero (t := .var x) trivial (by simp)]
          simp
        | pk k =>
          rw [mapAtom_pk,
            Term.stdFactors_of_standard_ne_zero (t := .pk (fN k)) trivial (by simp),
            Term.stdFactors_of_standard_ne_zero (t := .pk k) trivial (by simp)]
          simp
        | pair u v =>
          rw [mapAtom_pair,
            Term.stdFactors_of_standard_ne_zero (t := .pair _ _) trivial (by simp),
            Term.stdFactors_of_standard_ne_zero (t := .pair u v) trivial (by simp)]
          simp
        | senc u v =>
          rw [mapAtom_senc,
            Term.stdFactors_of_standard_ne_zero (t := .senc _ _) trivial (by simp),
            Term.stdFactors_of_standard_ne_zero (t := .senc u v) trivial (by simp)]
          simp
        | aenc u k =>
          rw [mapAtom_aenc,
            Term.stdFactors_of_standard_ne_zero (t := .aenc _ _) trivial (by simp),
            Term.stdFactors_of_standard_ne_zero (t := .aenc u k) trivial (by simp)]
          simp
        | xor ls =>
          have hsp := Term.isNormalized_xor_spec hwn
          have hwn' := isNormalized_mapAtom hfV hfN h0N hfN0 hwa hwn
          rw [mapAtom_xor] at hwn' ⊢
          have hsp' := Term.isNormalized_xor_spec hwn'
          rw [hsp.2.2.2, hsp'.2.2.2]
          ext s; simp
      rw [hsf_map (atomsIn_nf h0N ht) (Term.isNormalized_nf 0 _), Term.stdFactors_nf_xor]
      have hlist : ∀ l : List (Term ℕ ℕ ℕ), (∀ u ∈ l, u.treeSize ≤ n ∧ AtomsIn Vset Nset u) →
          (Term.nfXorSet 0 l).image (mapAtom fV fN) =
            Term.nfXorSet 0 (l.map (mapAtom fV fN)) := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as iha =>
          have ha := hl a List.mem_cons_self
          have has := fun u hu => hl u (List.mem_cons_of_mem a hu)
          rw [List.map_cons, Term.nfXorSet_cons, Term.nfXorSet_cons, ← iha has,
            ← ih a ha.1 ha.2, hsf_map (atomsIn_nf h0N ha.2) (Term.isNormalized_nf 0 a)]
          have hinj_sf : ∀ x ∈ Term.stdFactors 0 (Term.nf 0 a) ∪ Term.nfXorSet 0 as,
              AtomsIn Vset Nset x := by
            intro x hx
            rcases Finset.mem_union.mp hx with h1 | h2
            · have hnz : Term.nf 0 a ≠ .name 0 := fun hz => by
                rw [hz, Term.stdFactors_name_zero] at h1; exact Finset.notMem_empty _ h1
              exact atomsIn_of_mem_subterms (atomsIn_nf h0N ha.2) (Term.factor_mem_subterms
                ((Term.mem_factors_iff_mem_stdFactors (Term.isNormalized_nf 0 a) hnz).mpr h1))
            · have h2' : x ∈ Term.stdFactors 0 (Term.nf 0 (.xor as)) := by
                rwa [Term.stdFactors_nf_xor]
              have hnz : Term.nf 0 (.xor as) ≠ .name 0 := fun hz => by
                rw [hz, Term.stdFactors_name_zero] at h2'; exact Finset.notMem_empty _ h2'
              have hat_as : AtomsIn Vset Nset (.xor as) :=
                (atomsIn_xor _ _ _).mpr (fun u hu => (has u hu).2)
              exact atomsIn_of_mem_subterms (atomsIn_nf h0N hat_as) (Term.factor_mem_subterms
                ((Term.mem_factors_iff_mem_stdFactors (Term.isNormalized_nf 0 _) hnz).mpr h2'))
          ext w
          simp only [Finset.mem_image, Finset.mem_symmDiff]
          constructor
          · rintro ⟨x, hx, rfl⟩
            rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
            · left
              refine ⟨⟨x, hx1, rfl⟩, fun ⟨y, hy2, hyx⟩ => hx2 ?_⟩
              have hxy := mapAtom_injective_on hfV hfN (hinj_sf y (Finset.mem_union_right _ hy2))
                (hinj_sf x (Finset.mem_union_left _ hx1)) hyx
              exact hxy ▸ hy2
            · right
              refine ⟨⟨x, hx1, rfl⟩, fun ⟨y, hy1, hyx⟩ => hx2 ?_⟩
              have hxy := mapAtom_injective_on hfV hfN (hinj_sf y (Finset.mem_union_left _ hy1))
                (hinj_sf x (Finset.mem_union_right _ hx1)) hyx
              exact hxy ▸ hy1
          · rintro (⟨⟨x, hx1, rfl⟩, hnot⟩ | ⟨⟨x, hx1, rfl⟩, hnot⟩)
            · exact ⟨x, Or.inl ⟨hx1, fun hx2 => hnot ⟨x, hx2, rfl⟩⟩, rfl⟩
            · exact ⟨x, Or.inr ⟨hx1, fun hx2 => hnot ⟨x, hx2, rfl⟩⟩, rfl⟩
      exact hlist ts (fun u hu =>
        ⟨by have := Term.treeSize_lt_xor hu; omega, (atomsIn_xor _ _ _).mp ht u hu⟩)

theorem subterms_mapAtom_of_normalized {fV fN : ℕ → ℕ} {Vset Nset : Finset ℕ}
    (hfV : ∀ x ∈ Vset, ∀ y ∈ Vset, x < y → fV x < fV y)
    (hfN : ∀ a ∈ Nset, ∀ b ∈ Nset, a < b → fN a < fN b)
    (h0N : 0 ∈ Nset) (hfN0 : fN 0 = 0) :
    ∀ {t : Term ℕ ℕ ℕ}, AtomsIn Vset Nset t → Term.IsNormalized 0 t →
      Term.subterms (Function.Embedding.refl ℕ) (mapAtom fV fN t) =
        (Term.subterms (Function.Embedding.refl ℕ) t).image (mapAtom fV fN) := by
  let idE := Function.Embedding.refl ℕ
  suffices h : ∀ n (t : Term ℕ ℕ ℕ), t.treeSize ≤ n → AtomsIn Vset Nset t →
      Term.IsNormalized 0 t →
      Term.subterms idE (mapAtom fV fN t) = (Term.subterms idE t).image (mapAtom fV fN) from
    fun {t} ha hn => h t.treeSize t le_rfl ha hn
  intro n
  induction n with
  | zero => intro t hsz; exact absurd (Term.treeSize_pos t) (by omega)
  | succ n ih =>
    intro t hsz ha hn
    cases t with
    | var _ => simp
    | name _ => simp
    | pk _ => simp [Term.subterms_pk, idE]
    | pair u v =>
      simp only [Term.treeSize_pair] at hsz
      have hn1 : Term.IsNormalized 0 u := by
        have := hn.nf_eq; rw [Term.nf_pair] at this; exact (Term.pair.injEq .. ▸ this).1
      have hn2 : Term.IsNormalized 0 v := by
        have := hn.nf_eq; rw [Term.nf_pair] at this; exact (Term.pair.injEq .. ▸ this).2
      simp [Term.subterms_pair, Finset.image_union, ih u (by omega) ha.1 hn1,
        ih v (by omega) ha.2 hn2]
    | senc u v =>
      simp only [Term.treeSize_senc] at hsz
      have hn1 : Term.IsNormalized 0 u := by
        have := hn.nf_eq; rw [Term.nf_senc] at this; exact (Term.senc.injEq .. ▸ this).1
      have hn2 : Term.IsNormalized 0 v := by
        have := hn.nf_eq; rw [Term.nf_senc] at this; exact (Term.senc.injEq .. ▸ this).2
      simp [Term.subterms_senc, Finset.image_union, ih u (by omega) ha.1 hn1,
        ih v (by omega) ha.2 hn2]
    | aenc u k =>
      simp only [Term.treeSize_aenc] at hsz
      have hn1 : Term.IsNormalized 0 u := by
        have := hn.nf_eq; rw [Term.nf_aenc] at this; exact (Term.aenc.injEq .. ▸ this).1
      simp [Term.subterms_aenc, idE, ih u (by omega) ha.1 hn1]
    | xor ts =>
      have hsp := Term.isNormalized_xor_spec hn
      have hn' := isNormalized_mapAtom hfV hfN h0N hfN0 ha hn
      rw [mapAtom_xor] at hn' ⊢
      have hsp' := Term.isNormalized_xor_spec hn'
      rw [Term.subterms_xor_eq, Term.subterms_xor_eq, Finset.image_insert, mapAtom_xor]
      congr 1
      have hfac1 : (Term.xor ts).factors.toFinset = ts.toFinset := by
        ext u; rw [Multiset.mem_toFinset, Term.mem_factors_iff_mem_stdFactors hn (by simp),
          hsp.2.2.2]
      have hfac2 : (Term.xor (ts.map (mapAtom fV fN))).factors.toFinset =
          (ts.map (mapAtom fV fN)).toFinset := by
        ext u; rw [Multiset.mem_toFinset, Term.mem_factors_iff_mem_stdFactors hn' (by simp),
          hsp'.2.2.2]
      rw [hfac1, hfac2]
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, hwu⟩
        have hlt := Term.treeSize_lt_xor hu
        have hau := (atomsIn_xor Vset Nset ts).mp ha u hu
        rw [ih u (by omega) hau (hsp.2.2.1 u hu).2.2] at hwu
        rcases Finset.mem_image.mp hwu with ⟨x, hxu, rfl⟩
        exact ⟨x, ⟨u, hu, hxu⟩, rfl⟩
      · rintro ⟨x, ⟨u, hu, hxu⟩, rfl⟩
        have hlt := Term.treeSize_lt_xor hu
        have hau := (atomsIn_xor Vset Nset ts).mp ha u hu
        refine ⟨mapAtom fV fN u, ⟨u, hu, rfl⟩, ?_⟩
        rw [ih u (by omega) hau (hsp.2.2.1 u hu).2.2]
        exact Finset.mem_image_of_mem _ hxu

end Term

/-! ### Pushing normal derivations through `Term.mapAtom` -/

private theorem mem_termsList_of_mem :
    {ts : List (Term ℕ ℕ ℕ)} → (ps : DerivList 0 (Function.Embedding.refl ℕ) ts) →
    ∀ {u : Term ℕ ℕ ℕ}, u ∈ ts → u ∈ Derivation.termsList ps
  | [], .nil, _, hu => by cases hu
  | _ :: _, .cons π ps, _, hu => by
    rw [Derivation.termsList_cons, Finset.mem_union]
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact Or.inl (Derivation.conc_mem_terms π)
    · exact Or.inr (mem_termsList_of_mem ps hu')

mutual
  private def derivMapAtom {fV fN : ℕ → ℕ} {Vset Nset : Finset ℕ}
      (hfV : ∀ x ∈ Vset, ∀ y ∈ Vset, x < y → fV x < fV y)
      (hfN : ∀ a ∈ Nset, ∀ b ∈ Nset, a < b → fN a < fN b)
      (h0N : 0 ∈ Nset) (hfN0 : fN 0 = 0) :
      {t : Term ℕ ℕ ℕ} → (π : Derivation 0 (Function.Embedding.refl ℕ) t) →
      (∀ u ∈ π.terms, Term.AtomsIn Vset Nset u) →
      Derivation 0 (Function.Embedding.refl ℕ) (Term.mapAtom fV fN t)
    | t, .ax hnorm, hterms =>
      .ax (Term.isNormalized_mapAtom hfV hfN h0N hfN0
        (hterms t (by rw [Derivation.terms_ax]; exact Finset.mem_singleton_self t)) hnorm)
    | .pk k, .pk π₁, hterms =>
      .pk (derivMapAtom hfV hfN h0N hfN0 π₁ (fun u hu =>
        hterms u (by rw [Derivation.terms_pk]; exact Finset.mem_insert_of_mem hu)))
    | .pair u v, .pair π₁ π₂, hterms =>
      .pair
        (derivMapAtom hfV hfN h0N hfN0 π₁ (fun w hw =>
          hterms w (by
            rw [Derivation.terms_pair]
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hw))))
        (derivMapAtom hfV hfN h0N hfN0 π₂ (fun w hw =>
          hterms w (by
            rw [Derivation.terms_pair]
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hw))))
    | .senc u v, .senc π₁ π₂, hterms =>
      .senc
        (derivMapAtom hfV hfN h0N hfN0 π₁ (fun w hw =>
          hterms w (by
            rw [Derivation.terms_senc]
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hw))))
        (derivMapAtom hfV hfN h0N hfN0 π₂ (fun w hw =>
          hterms w (by
            rw [Derivation.terms_senc]
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hw))))
    | .aenc u k, .aenc π₁ π₂, hterms =>
      .aenc
        (derivMapAtom hfV hfN h0N hfN0 π₁ (fun w hw =>
          hterms w (by
            rw [Derivation.terms_aenc]
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hw))))
        (derivMapAtom hfV hfN h0N hfN0 π₂ (fun w hw =>
          hterms w (by
            rw [Derivation.terms_aenc]
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hw))))
    | u, .splitL π₁, hterms =>
      .splitL (derivMapAtom hfV hfN h0N hfN0 π₁ (fun w hw =>
        hterms w (by rw [Derivation.terms_splitL]; exact Finset.mem_insert_of_mem hw)))
    | v, .splitR π₁, hterms =>
      .splitR (derivMapAtom hfV hfN h0N hfN0 π₁ (fun w hw =>
        hterms w (by rw [Derivation.terms_splitR]; exact Finset.mem_insert_of_mem hw)))
    | u, .sdec π₁ π₂, hterms =>
      .sdec
        (derivMapAtom hfV hfN h0N hfN0 π₁ (fun w hw =>
          hterms w (by
            rw [Derivation.terms_sdec]
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hw))))
        (derivMapAtom hfV hfN h0N hfN0 π₂ (fun w hw =>
          hterms w (by
            rw [Derivation.terms_sdec]
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hw))))
    | u, .adec π₁ π₂, hterms =>
      .adec
        (derivMapAtom hfV hfN h0N hfN0 π₁ (fun w hw =>
          hterms w (by
            rw [Derivation.terms_adec]
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hw))))
        (derivMapAtom hfV hfN h0N hfN0 π₂ (fun w hw =>
          hterms w (by
            rw [Derivation.terms_adec]
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hw))))
    | t, .xor (ts := ts) ps hnf, hterms =>
      .xor (derivListMapAtom hfV hfN h0N hfN0 ps (fun w hw =>
        hterms w (by rw [Derivation.terms_xor]; exact Finset.mem_insert_of_mem hw))) (by
        have hts : Term.AtomsIn Vset Nset (.xor ts) := (Term.atomsIn_xor _ _ _).mpr (fun u hu =>
          hterms u (by
            rw [Derivation.terms_xor]
            exact Finset.mem_insert_of_mem (mem_termsList_of_mem ps hu)))
        rw [← Term.mapAtom_xor, ← Term.mapAtom_nf hfV hfN h0N hfN0 hts, hnf])

  private def derivListMapAtom {fV fN : ℕ → ℕ} {Vset Nset : Finset ℕ}
      (hfV : ∀ x ∈ Vset, ∀ y ∈ Vset, x < y → fV x < fV y)
      (hfN : ∀ a ∈ Nset, ∀ b ∈ Nset, a < b → fN a < fN b)
      (h0N : 0 ∈ Nset) (hfN0 : fN 0 = 0) :
      {ts : List (Term ℕ ℕ ℕ)} → (ps : DerivList 0 (Function.Embedding.refl ℕ) ts) →
      (∀ u ∈ Derivation.termsList ps, Term.AtomsIn Vset Nset u) →
      DerivList 0 (Function.Embedding.refl ℕ) (ts.map (Term.mapAtom fV fN))
    | [], .nil, _ => .nil
    | _ :: _, .cons π ps, hterms =>
      .cons
        (derivMapAtom hfV hfN h0N hfN0 π (fun w hw =>
          hterms w (by rw [Derivation.termsList_cons]; exact Finset.mem_union_left _ hw)))
        (derivListMapAtom hfV hfN h0N hfN0 ps (fun w hw =>
          hterms w (by rw [Derivation.termsList_cons]; exact Finset.mem_union_right _ hw)))
end

mutual
  private theorem axioms_derivMapAtom {fV fN : ℕ → ℕ} {Vset Nset : Finset ℕ}
      (hfV : ∀ x ∈ Vset, ∀ y ∈ Vset, x < y → fV x < fV y)
      (hfN : ∀ a ∈ Nset, ∀ b ∈ Nset, a < b → fN a < fN b)
      (h0N : 0 ∈ Nset) (hfN0 : fN 0 = 0) :
      {t : Term ℕ ℕ ℕ} → (π : Derivation 0 (Function.Embedding.refl ℕ) t) →
      (ht : ∀ u ∈ π.terms, Term.AtomsIn Vset Nset u) →
      (derivMapAtom hfV hfN h0N hfN0 π ht).axioms = π.axioms.image (Term.mapAtom fV fN)
    | _, .ax _, _ => by simp [derivMapAtom]
    | _, .pk π₁, ht => by
      simp only [derivMapAtom]
      exact (Derivation.axioms_pk _).trans
        ((axioms_derivMapAtom hfV hfN h0N hfN0 π₁ _).trans (by rw [Derivation.axioms_pk]))
    | _, .pair π₁ π₂, ht => by
      simp only [derivMapAtom]
      refine (Derivation.axioms_pair _ _).trans ?_
      rw [Derivation.axioms_pair, Finset.image_union]
      exact congrArg₂ (· ∪ ·)
        (axioms_derivMapAtom hfV hfN h0N hfN0 π₁ _) (axioms_derivMapAtom hfV hfN h0N hfN0 π₂ _)
    | _, .senc π₁ π₂, ht => by
      simp only [derivMapAtom]
      refine (Derivation.axioms_senc _ _).trans ?_
      rw [Derivation.axioms_senc, Finset.image_union]
      exact congrArg₂ (· ∪ ·)
        (axioms_derivMapAtom hfV hfN h0N hfN0 π₁ _) (axioms_derivMapAtom hfV hfN h0N hfN0 π₂ _)
    | _, .aenc π₁ π₂, ht => by
      simp only [derivMapAtom]
      refine (Derivation.axioms_aenc _ _).trans ?_
      rw [Derivation.axioms_aenc, Finset.image_union]
      exact congrArg₂ (· ∪ ·)
        (axioms_derivMapAtom hfV hfN h0N hfN0 π₁ _) (axioms_derivMapAtom hfV hfN h0N hfN0 π₂ _)
    | _, .splitL π₁, ht => by
      simp only [derivMapAtom]
      exact (Derivation.axioms_splitL _).trans
        ((axioms_derivMapAtom hfV hfN h0N hfN0 π₁ _).trans (by rw [Derivation.axioms_splitL]))
    | _, .splitR π₁, ht => by
      simp only [derivMapAtom]
      exact (Derivation.axioms_splitR _).trans
        ((axioms_derivMapAtom hfV hfN h0N hfN0 π₁ _).trans (by rw [Derivation.axioms_splitR]))
    | _, .sdec π₁ π₂, ht => by
      simp only [derivMapAtom]
      refine (Derivation.axioms_sdec _ _).trans ?_
      rw [Derivation.axioms_sdec, Finset.image_union]
      exact congrArg₂ (· ∪ ·)
        (axioms_derivMapAtom hfV hfN h0N hfN0 π₁ _) (axioms_derivMapAtom hfV hfN h0N hfN0 π₂ _)
    | _, .adec π₁ π₂, ht => by
      simp only [derivMapAtom]
      refine (Derivation.axioms_adec _ _).trans ?_
      rw [Derivation.axioms_adec, Finset.image_union]
      exact congrArg₂ (· ∪ ·)
        (axioms_derivMapAtom hfV hfN h0N hfN0 π₁ _) (axioms_derivMapAtom hfV hfN h0N hfN0 π₂ _)
    | _, .xor ps _, ht => by
      simp only [derivMapAtom]
      exact (Derivation.axioms_xor _ _).trans
        ((axioms_derivListMapAtom hfV hfN h0N hfN0 ps _).trans (by rw [Derivation.axioms_xor]))

  private theorem axioms_derivListMapAtom {fV fN : ℕ → ℕ} {Vset Nset : Finset ℕ}
      (hfV : ∀ x ∈ Vset, ∀ y ∈ Vset, x < y → fV x < fV y)
      (hfN : ∀ a ∈ Nset, ∀ b ∈ Nset, a < b → fN a < fN b)
      (h0N : 0 ∈ Nset) (hfN0 : fN 0 = 0) :
      {ts : List (Term ℕ ℕ ℕ)} → (ps : DerivList 0 (Function.Embedding.refl ℕ) ts) →
      (ht : ∀ u ∈ Derivation.termsList ps, Term.AtomsIn Vset Nset u) →
      Derivation.axiomsList (derivListMapAtom hfV hfN h0N hfN0 ps ht) =
        (Derivation.axiomsList ps).image (Term.mapAtom fV fN)
    | [], .nil, _ => by simp [derivListMapAtom]
    | _ :: _, .cons π ps, ht => by
      rw [derivListMapAtom, Derivation.axiomsList_cons, Derivation.axiomsList_cons,
        Finset.image_union, axioms_derivMapAtom hfV hfN h0N hfN0 π,
        axioms_derivListMapAtom hfV hfN h0N hfN0 ps]
end

/-- Order-preserving atom renaming preserves Dolev-Yao-XOR derivability. -/
theorem derives_mapAtom {fV fN : ℕ → ℕ} {Vset Nset : Finset ℕ}
    (hfV : ∀ x ∈ Vset, ∀ y ∈ Vset, x < y → fV x < fV y)
    (hfN : ∀ a ∈ Nset, ∀ b ∈ Nset, a < b → fN a < fN b)
    (h0N : 0 ∈ Nset) (hfN0 : fN 0 = 0)
    {X : Finset (Term ℕ ℕ ℕ)} {t : Term ℕ ℕ ℕ}
    (hX : ∀ u ∈ X, Term.AtomsIn Vset Nset u) (ht : Term.AtomsIn Vset Nset t)
    (hder : Derivation.Derives 0 (Function.Embedding.refl ℕ) X t) :
    Derivation.Derives 0 (Function.Embedding.refl ℕ)
      (X.image (Term.mapAtom fV fN)) (Term.mapAtom fV fN t) := by
  rcases Derivation.exists_normal_derivation hder with ⟨π, hπ_norm, hπ_ax⟩
  have hsub := (Derivation.subterm_property π hπ_norm hπ_ax).1
  have hterms : ∀ u ∈ π.terms, Term.AtomsIn Vset Nset u := by
    intro u hu
    rcases Term.mem_subtermsSet.mp (hsub hu) with ⟨v, hv, huv⟩
    rcases Finset.mem_insert.mp hv with rfl | hvx
    · exact Term.atomsIn_of_mem_subterms ht huv
    · exact Term.atomsIn_of_mem_subterms (hX v hvx) huv
  refine ⟨derivMapAtom hfV hfN h0N hfN0 π hterms, ?_⟩
  rw [axioms_derivMapAtom hfV hfN h0N hfN0 π hterms]
  exact Finset.image_subset_image hπ_ax

end Papers.arxiv_2506_24072

