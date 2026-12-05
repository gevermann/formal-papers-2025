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
# Literal-Zap Counterexamples and Non-Vacuity Witnesses for `σ*`

This module provides compiling standard-Lean-axiom counterexamples to the literal `zapLiteral`
formulations of Lemma `lem:stzapnfintsub` and Theorem `thm:vintsub-small` (`main.tex:728–753`),
together with a concrete non-degenerate joint non-vacuity witness showing that the repaired small
substitution `smallSubst` strictly shrinks an attack substitution to size `≤ |T_p|`.

## Main results

* `Papers.arxiv_2506_24072.counterexample_lem_stzapnfintsub_literal`: concrete 1-bounded attack
  (with `0 ∈ X₀`) where `zapLiteral(nf(T_p σ))` is not closed under subterms.
* `Papers.arxiv_2506_24072.counterexample_thm_vintsub_small_literal`: parametric family of
  1-bounded attacks (with `0 ∈ X₀`) where `‖σ*_lit‖ ≥ |T_p| + M` for arbitrarily large `M`.
* `Papers.arxiv_2506_24072.non_vacuity_smallSubst_attack_shrinks`: concrete 1-bounded attack
  witness where `‖σ*‖ ≤ |T_p| < ‖σ‖` under repaired `smallSubst`.
-/

public section

namespace Papers.arxiv_2506_24072

universe u v w

/-! ### Counterexamples to literal `zapLiteral` in `lem:stzapnfintsub` and `thm:vintsub-small` -/

section LiteralZapCounterexamples

private theorem apply_idSub_ss {V : Type u} {N : Type v} {K : Type w}
    (σ : Subst V N K) (h : ∀ x, σ.toFun x = .var x) (t : Term V N K) : σ.apply t = t := by
  suffices hm : ∀ n (t : Term V N K), t.treeSize ≤ n → σ.apply t = t from hm t.treeSize t le_rfl
  intro n
  induction n with
  | zero => intro t ht; exact absurd (Term.treeSize_pos t) (by omega)
  | succ n ih =>
    intro t ht
    cases t with
    | var x => rw [Subst.apply_var, h x]
    | name _ => simp
    | pk _ => simp
    | pair u v =>
      simp only [Term.treeSize_pair] at ht
      rw [Subst.apply_pair, ih u (by omega), ih v (by omega)]
    | senc u v =>
      simp only [Term.treeSize_senc] at ht
      rw [Subst.apply_senc, ih u (by omega), ih v (by omega)]
    | aenc u k =>
      simp only [Term.treeSize_aenc] at ht
      rw [Subst.apply_aenc, ih u (by omega)]
    | xor ts =>
      rw [Subst.apply_xor]
      congr 1
      have hl : ∀ l : List (Term V N K), (∀ w ∈ l, w.treeSize ≤ n) → l.map σ.apply = l := by
        intro l hlt
        induction l with
        | nil => rfl
        | cons a as iha =>
          simp only [List.map_cons, ih a (hlt a List.mem_cons_self),
            iha (fun w hw => hlt w (List.mem_cons_of_mem a hw))]
      exact hl ts (fun w hw => by have := Term.treeSize_lt_xor hw; omega)

/-- Parametric family of valid 1-bounded attacks (with `0 ∈ X₀`) whose intruder substitution
XOR-masks `c₁` and `c₂` with `n` fresh atomic names `4, …, 4 + n - 1`. Literal `zapLiteral`
leaves all `n` fresh names intact, refuting both `lem:stzapnfintsub` (for `n ≥ 1`) and
`thm:vintsub-small` (with arbitrarily large gap `‖σ*_lit‖ - |T_p| ≥ M` for `n = M + 8`). -/
private theorem literal_zap_counterexample_family (n : ℕ) (hn : 1 ≤ n) :
    ∃ (prot : Protocol ℕ ℕ ℕ) (sessions : Fin 1 → Session ℕ ℕ ℕ)
      (ξ : List (Term ℕ ℕ ℕ × Term ℕ ℕ ℕ)) (σ : Subst ℕ ℕ ℕ),
      prot.WellFormed 0 (Function.Embedding.refl ℕ) ∧
      IsAttackOfSessions 0 (Function.Embedding.refl ℕ) 1 prot sessions ξ σ ∧
      Term.name 0 ∈ prot.initKnowledge ∧
      (constSet (Function.Embedding.refl ℕ) 1 prot sessions ξ).card ≤ 8 ∧
      let T_p := constSet (Function.Embedding.refl ℕ) 1 prot sessions ξ
      let Tset := typedSet 0 (Function.Embedding.refl ℕ) 1 prot sessions ξ σ
      let Z := (σ.nfApplySet 0 T_p).image (zapLiteral 0 Tset)
      (∃ u ∈ Z, Term.name 4 ∈ Term.subterms (Function.Embedding.refl ℕ) u ∧ Term.name 4 ∉ Z) ∧
      n ≤ (smallSubstLiteral 0 Tset σ).dagSize (Function.Embedding.refl ℕ) ∧
      n ≤ σ.dagSize (Function.Embedding.refl ℕ) := by
  let idKey : ℕ ↪ ℕ := Function.Embedding.refl ℕ
  let c₁ : Term ℕ ℕ ℕ := .name 2
  let c₂ : Term ℕ ℕ ℕ := .name 3
  let sec : Term ℕ ℕ ℕ := .name 1
  let vx : Term ℕ ℕ ℕ := .var 0
  let vy : Term ℕ ℕ ℕ := .var 1
  let c₁c₂ : Term ℕ ℕ ℕ := Term.nf 0 (.xor [c₁, c₂])
  let xy : Term ℕ ℕ ℕ := Term.nf 0 (.xor [vx, vy])
  let fresh : List (Term ℕ ℕ ℕ) := (List.range n).map (fun i => .name (4 + i))
  let tx : Term ℕ ℕ ℕ := Term.nf 0 (.xor (c₁ :: fresh))
  let ty : Term ℕ ℕ ℕ := Term.nf 0 (.xor (c₂ :: fresh))
  have htx_norm : Term.IsNormalized 0 tx := Term.isNormalized_nf 0 _
  have hty_norm : Term.IsNormalized 0 ty := Term.isNormalized_nf 0 _
  have hc₁c₂_norm : Term.IsNormalized 0 c₁c₂ := Term.isNormalized_nf 0 _
  have hxy_norm : Term.IsNormalized 0 xy := Term.isNormalized_nf 0 _
  have hfresh_nd : fresh.Nodup := by
    refine List.Nodup.map (fun i j h => ?_) List.nodup_range
    simp only [Term.name.injEq] at h; omega
  have hfresh_spec : ∀ u ∈ fresh, u.IsStandard ∧ u ≠ .name 0 ∧ Term.IsNormalized 0 u := by
    intro u hu
    rcases List.mem_map.mp hu with ⟨i, _, rfl⟩
    exact ⟨trivial, by simp, Term.isNormalized_name 0 _⟩
  have hc₁_not_fresh : c₁ ∉ fresh := by
    intro h; rcases List.mem_map.mp h with ⟨i, _, hi⟩
    simp only [c₁, Term.name.injEq] at hi; omega
  have hc₂_not_fresh : c₂ ∉ fresh := by
    intro h; rcases List.mem_map.mp h with ⟨i, _, hi⟩
    simp only [c₂, Term.name.injEq] at hi; omega
  have htx_sf : Term.stdFactors 0 tx = insert c₁ fresh.toFinset := by
    rw [Term.stdFactors_nf_xor, Term.nfXorSet_of_nodup_standard
      (List.nodup_cons.mpr ⟨hc₁_not_fresh, hfresh_nd⟩)]
    · simp
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact ⟨trivial, by simp [c₁], Term.isNormalized_name 0 2⟩
      · exact hfresh_spec u hu'
  have hty_sf : Term.stdFactors 0 ty = insert c₂ fresh.toFinset := by
    rw [Term.stdFactors_nf_xor, Term.nfXorSet_of_nodup_standard
      (List.nodup_cons.mpr ⟨hc₂_not_fresh, hfresh_nd⟩)]
    · simp
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact ⟨trivial, by simp [c₂], Term.isNormalized_name 0 3⟩
      · exact hfresh_spec u hu'
  have hc₁c₂_sf : Term.stdFactors 0 c₁c₂ = {c₁, c₂} := by
    rw [Term.stdFactors_nf_xor, Term.nfXorSet_of_nodup_standard (by simp [c₁, c₂])]
    · simp
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact ⟨trivial, by simp [c₁], Term.isNormalized_name 0 2⟩
      · exact ⟨trivial, by simp [c₂], Term.isNormalized_name 0 3⟩
  have hxy_sf : Term.stdFactors 0 xy = {vx, vy} := by
    rw [Term.stdFactors_nf_xor, Term.nfXorSet_of_nodup_standard (by simp [vx, vy])]
    · simp
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact ⟨trivial, by simp [vx], Term.isNormalized_var 0 0⟩
      · exact ⟨trivial, by simp [vy], Term.isNormalized_var 0 1⟩
  have htx_ns : ¬ tx.IsStandard := by
    intro hstd
    by_cases h0 : tx = .name 0
    · have hsf : Term.stdFactors 0 tx = ∅ := by rw [h0, Term.stdFactors_name_zero]
      have hm : c₁ ∈ Term.stdFactors 0 tx := by rw [htx_sf]; exact Finset.mem_insert_self _ _
      rw [hsf] at hm; exact Finset.notMem_empty _ hm
    · have hsf := Term.stdFactors_of_standard_ne_zero hstd h0
      rw [htx_sf] at hsf
      have hm1 : c₁ = tx := Finset.mem_singleton.mp (hsf ▸ Finset.mem_insert_self _ _)
      have h4fresh : Term.name (V := ℕ) (K := ℕ) 4 ∈ fresh :=
        List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩
      have hm2 : Term.name (V := ℕ) (K := ℕ) 4 = tx :=
        Finset.mem_singleton.mp
          (hsf ▸ Finset.mem_insert_of_mem (List.mem_toFinset.mpr h4fresh))
      exact absurd (hm1.trans hm2.symm) (by simp [c₁])
  have hty_ns : ¬ ty.IsStandard := by
    intro hstd
    by_cases h0 : ty = .name 0
    · have hsf : Term.stdFactors 0 ty = ∅ := by rw [h0, Term.stdFactors_name_zero]
      have hm : c₂ ∈ Term.stdFactors 0 ty := by rw [hty_sf]; exact Finset.mem_insert_self _ _
      rw [hsf] at hm; exact Finset.notMem_empty _ hm
    · have hsf := Term.stdFactors_of_standard_ne_zero hstd h0
      rw [hty_sf] at hsf
      have hm1 : c₂ = ty := Finset.mem_singleton.mp (hsf ▸ Finset.mem_insert_self _ _)
      have h4fresh : Term.name (V := ℕ) (K := ℕ) 4 ∈ fresh :=
        List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩
      have hm2 : Term.name (V := ℕ) (K := ℕ) 4 = ty :=
        Finset.mem_singleton.mp
          (hsf ▸ Finset.mem_insert_of_mem (List.mem_toFinset.mpr h4fresh))
      exact absurd (hm1.trans hm2.symm) (by simp [c₂])
  have hc₁c₂_ns : ¬ c₁c₂.IsStandard := by
    intro hstd
    by_cases h0 : c₁c₂ = .name 0
    · have hsf : Term.stdFactors 0 c₁c₂ = ∅ := by rw [h0, Term.stdFactors_name_zero]
      have hm : c₁ ∈ Term.stdFactors 0 c₁c₂ := by rw [hc₁c₂_sf]; exact Finset.mem_insert_self _ _
      rw [hsf] at hm; exact Finset.notMem_empty _ hm
    · have hsf := Term.stdFactors_of_standard_ne_zero hstd h0
      rw [hc₁c₂_sf] at hsf
      have hm1 : c₁ = c₁c₂ := Finset.mem_singleton.mp (hsf ▸ Finset.mem_insert_self _ _)
      have hm2 : c₂ = c₁c₂ :=
        Finset.mem_singleton.mp (hsf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact absurd (hm1.trans hm2.symm) (by simp [c₁, c₂])
  have hxy_ns : ¬ xy.IsStandard := by
    intro hstd
    by_cases h0 : xy = .name 0
    · have hsf : Term.stdFactors 0 xy = ∅ := by rw [h0, Term.stdFactors_name_zero]
      have hm : vx ∈ Term.stdFactors 0 xy := by rw [hxy_sf]; exact Finset.mem_insert_self _ _
      rw [hsf] at hm; exact Finset.notMem_empty _ hm
    · have hsf := Term.stdFactors_of_standard_ne_zero hstd h0
      rw [hxy_sf] at hsf
      have hm1 : vx = xy := Finset.mem_singleton.mp (hsf ▸ Finset.mem_insert_self _ _)
      have hm2 : vy = xy :=
        Finset.mem_singleton.mp (hsf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact absurd (hm1.trans hm2.symm) (by simp [vx, vy])
  have htx_ground : tx.IsGround := by
    simp only [Term.isGround_iff_vars_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have h1 := Term.vars_nf_subset 0 _ hx
    rw [Term.vars_xor_cons] at h1
    simp only [c₁, Term.vars_name, Finset.empty_union] at h1
    have hfl : ∀ l : List (Term ℕ ℕ ℕ), (∀ w ∈ l, w.IsGround) → (Term.xor l).vars = ∅ := by
      intro l hl
      induction l with
      | nil => exact Term.vars_xor_nil
      | cons a as ihl =>
        rw [Term.vars_xor_cons, hl a List.mem_cons_self,
          ihl (fun w hw => hl w (List.mem_cons_of_mem a hw)), Finset.union_empty]
    have hfg : (Term.xor fresh).vars = ∅ := hfl fresh (fun w hw => by
      rcases List.mem_map.mp hw with ⟨i, _, rfl⟩; exact Term.isGround_name _)
    rw [hfg] at h1; exact Finset.notMem_empty x h1
  have hty_ground : ty.IsGround := by
    simp only [Term.isGround_iff_vars_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have h1 := Term.vars_nf_subset 0 _ hx
    rw [Term.vars_xor_cons] at h1
    simp only [c₂, Term.vars_name, Finset.empty_union] at h1
    have hfl : ∀ l : List (Term ℕ ℕ ℕ), (∀ w ∈ l, w.IsGround) → (Term.xor l).vars = ∅ := by
      intro l hl
      induction l with
      | nil => exact Term.vars_xor_nil
      | cons a as ihl =>
        rw [Term.vars_xor_cons, hl a List.mem_cons_self,
          ihl (fun w hw => hl w (List.mem_cons_of_mem a hw)), Finset.union_empty]
    have hfg : (Term.xor fresh).vars = ∅ := hfl fresh (fun w hw => by
      rcases List.mem_map.mp hw with ⟨i, _, rfl⟩; exact Term.isGround_name _)
    rw [hfg] at h1; exact Finset.notMem_empty x h1
  have hc₁c₂_ground : c₁c₂.IsGround := by
    simp only [Term.isGround_iff_vars_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have h1 := Term.vars_nf_subset 0 _ hx
    simp [Term.vars_xor_cons, Term.vars_xor_nil, c₁, c₂] at h1
  have hxy_vars : xy.vars = {0, 1} := by
    ext x
    constructor
    · intro hx
      have h1 := Term.vars_nf_subset 0 _ hx
      simpa [Term.vars_xor_cons, Term.vars_xor_nil, vx, vy] using h1
    · intro hx
      have hxy_nz : xy ≠ .name 0 := fun h => hxy_ns (by rw [h]; trivial)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · have hvf : vx ∈ xy.factors :=
          (Term.mem_factors_iff_mem_stdFactors (Term.isNormalized_nf 0 _) hxy_nz).mpr
            (by rw [hxy_sf]; exact Finset.mem_insert_self _ _)
        exact Term.vars_subset_of_mem_factors hvf (by simp [vx])
      · have hvf : vy ∈ xy.factors :=
          (Term.mem_factors_iff_mem_stdFactors (Term.isNormalized_nf 0 _) hxy_nz).mpr
            (by rw [hxy_sf]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        exact Term.vars_subset_of_mem_factors hvf (by simp [vy])
  let role : Role ℕ ℕ ℕ := { initTerms := ∅, steps := [(xy, xy)] }
  let prot : Protocol ℕ ℕ ℕ := { initKnowledge := {.name 0, c₁c₂, sec}, roles := [role] }
  let idSub : Subst ℕ ℕ ℕ := { dom := ∅, toFun := Term.var, map_notMem := fun _ _ => rfl }
  let ses : Session ℕ ℕ ℕ := { role := role, honSubst := idSub }
  let sessions : Fin 1 → Session ℕ ℕ ℕ := fun _ => ses
  let ξ : List (Term ℕ ℕ ℕ × Term ℕ ℕ ℕ) := [(xy, xy)]
  let σ : Subst ℕ ℕ ℕ :=
    { dom := {0, 1}
      toFun := fun x => if x = 0 then tx else if x = 1 then ty else .var x
      map_notMem := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [hx.1, hx.2] }
  have hprot : prot.WellFormed 0 idKey := by
    refine ⟨?_, ?_⟩
    · intro t ht
      simp only [prot, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact ⟨Term.isGround_name 0, Term.isNormalized_name 0 0⟩
      · exact ⟨hc₁c₂_ground, Term.isNormalized_nf 0 _⟩
      · exact ⟨Term.isGround_name 1, Term.isNormalized_name 0 1⟩
    · intro r hr
      simp only [prot, List.mem_singleton] at hr; subst hr
      refine ⟨by simp [role], ?_, ?_, ?_⟩
      · intro p hp
        simp only [role, List.mem_singleton] at hp; subst hp
        exact ⟨Term.isNormalized_nf 0 _, Term.isNormalized_nf 0 _⟩
      · intro x hx
        rcases Term.mem_varsSet.mp hx with ⟨_, hm, _⟩
        exact False.elim (Finset.notMem_empty _ hm)
      · intro j hj
        have hj0 : j = 0 := by simp only [role, List.length_singleton] at hj; omega
        subst hj0
        exact Derivation.derives_of_mem (Finset.mem_union_right _
          (mem_receivesUpTo.mpr ⟨0, le_rfl, by simp [role], rfl⟩)) (Term.isNormalized_nf 0 _)
  have hid_apply : ∀ t : Term ℕ ℕ ℕ, idSub.apply t = t := apply_idSub_ss idSub (fun _ => rfl)
  have hinst : ses.instSteps = ξ := by
    rw [Session.instSteps_eq]; simp [ses, role, hid_apply, ξ]
  have hag_empty : role.agVars = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rcases (Role.mem_agVars_iff role x).mp hx with ⟨j, hj, hxs, hxnot⟩
    have hj0 : j = 0 := by simp only [role, List.length_singleton] at hj; omega
    subst hj0
    exact hxnot (Term.mem_varsSet.mpr ⟨xy, mem_receivesUpTo.mpr ⟨0, le_rfl, by simp [role], rfl⟩,
      hxs⟩)
  have hxy_sigma : Term.nf 0 (σ.apply xy) = c₁c₂ := by
    change Term.nf 0 (σ.apply (Term.nf 0 (.xor [vx, vy]))) = c₁c₂
    rw [Subst.nf_apply_nf_xor, ← hc₁c₂_norm.nf_eq, Term.nf_eq_iff_stdFactors_eq,
      Term.stdFactors_nf_xor, hc₁c₂_norm.nf_eq, hc₁c₂_sf]
    have h0 : σ.apply vx = tx := by simp [σ, vx]
    have h1 : σ.apply vy = ty := by simp [σ, vy]
    simp only [List.map_cons, List.map_nil, h0, h1, Term.nfXorSet_cons, Term.nfXorSet_nil,
      htx_norm.nf_eq, hty_norm.nf_eq, htx_sf, hty_sf]
    ext u
    have hc12 : c₁ ≠ c₂ := by simp [c₁, c₂]
    by_cases huc1 : u = c₁
    · subst huc1
      have hnot : c₁ ∉ fresh.toFinset := by simpa [List.mem_toFinset] using hc₁_not_fresh
      simp [Finset.mem_symmDiff, hc12, hnot]
    · by_cases huc2 : u = c₂
      · subst huc2
        have hnot : c₂ ∉ fresh.toFinset := by simpa [List.mem_toFinset] using hc₂_not_fresh
        simp [Finset.mem_symmDiff, Ne.symm hc12, hnot]
      · simp [Finset.mem_symmDiff, huc1, huc2]
  have hσ_dom : σ.dom = Term.varsSet (stepTerms ξ) := by
    ext x
    simp only [σ, Finset.mem_insert, Finset.mem_singleton, Term.mem_varsSet]
    constructor
    · intro hx
      refine ⟨xy, mem_stepTerms.mpr ⟨(xy, xy), List.mem_cons_self, Or.inl rfl⟩, ?_⟩
      rw [hxy_vars]; simpa using hx
    · rintro ⟨w, hw, hxw⟩
      rcases mem_stepTerms.mp hw with ⟨p, hp, rfl | rfl⟩
      · simp only [ξ, List.mem_singleton] at hp; subst hp
        rw [hxy_vars] at hxw; simpa using hxw
      · simp only [ξ, List.mem_singleton] at hp; subst hp
        rw [hxy_vars] at hxw; simpa using hxw
  have hrun : IsRunOfSessions 0 idKey prot sessions ξ σ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hσ_dom, ?_⟩
    · intro i
      refine ⟨by simp [sessions, ses, prot], ?_, ?_, ?_⟩
      · intro x hx; rw [hag_empty] at hx; exact absurd hx (Finset.notMem_empty x)
      · intro x _; exact ⟨x, rfl⟩
      · intro p hp
        rw [show (sessions i).instSteps = ξ from hinst] at hp
        simp only [ξ, List.mem_singleton] at hp; subst hp
        exact ⟨Term.isNormalized_nf 0 _, Term.isNormalized_nf 0 _⟩
    · intro i j hij; exact absurd (Subsingleton.elim i j) hij
    · refine ⟨[(0, (xy, xy))], rfl, fun i => ?_⟩
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0; dsimp only
      rw [show (sessions 0).instSteps = ξ from hinst]; simp [ξ]
    · intro x hx
      simp only [σ, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · simpa using Term.isNormalized_nf 0 (Term.xor (c₁ :: fresh))
      · simpa using Term.isNormalized_nf 0 (Term.xor (c₂ :: fresh))
    · intro x hx
      simp only [σ, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · simpa using htx_ground
      · simpa using hty_ground
    · intro j hj
      have hj0 : j = 0 := by simp only [ξ, List.length_singleton] at hj; omega
      subst hj0
      have hr_eq : Term.nf 0 (σ.apply (ξ[0]).1) = c₁c₂ := hxy_sigma
      rw [hr_eq]
      have hmem : c₁c₂ ∈ σ.nfApplySet 0 (knowledgeAt prot.initKnowledge ξ 0) :=
        Subst.mem_nfApplySet.mpr ⟨c₁c₂, mem_knowledgeAt.mpr
          (Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))), by
            rw [σ.apply_eq_self_of_isGround hc₁c₂_ground,
              (Term.isNormalized_nf 0 (.xor [c₁, c₂])).nf_eq]⟩
      exact Derivation.derives_of_mem hmem (Term.isNormalized_nf 0 _)
  have hatk : IsAttackOfSessions 0 idKey 1 prot sessions ξ σ := by
    refine ⟨hrun, ?_⟩
    have hsec : sec ∈ σ.nfApplySet 0 (knowledgeAt prot.initKnowledge ξ ξ.length) :=
      Subst.mem_nfApplySet.mpr ⟨sec, mem_knowledgeAt.mpr
        (Or.inl (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))),
        by simp [sec]⟩
    exact Derivation.derives_of_mem hsec (Term.isNormalized_name 0 1)
  let T_p := constSet idKey 1 prot sessions ξ
  let Tset := typedSet 0 idKey 1 prot sessions ξ σ
  let Z := (σ.nfApplySet 0 T_p).image (zapLiteral 0 Tset)
  have hTp_sub : T_p ⊆ {.name 0, c₁c₂, c₁, c₂, sec, xy, vx, vy} := by
    intro w hw
    rcases mem_constSet.mp hw with ⟨u, hu, hwu⟩
    have hu_cases : u = .name 0 ∨ u = c₁c₂ ∨ u = sec ∨ u = xy := by
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_singleton, prot, sessions, ses, Session.mem_instInit, role,
        Finset.notMem_empty, false_and, exists_false, or_false, Finset.mem_insert,
        mem_stepTerms, ξ, List.mem_singleton] at hu
      rcases hu with ((h | ⟨p, rfl, rfl | rfl⟩) | rfl) <;> tauto
    rcases hu_cases with rfl | rfl | rfl | rfl
    · simp only [Term.subterms_name, Finset.mem_singleton] at hwu; subst hwu; simp
    · cases hc_eq : c₁c₂ with
      | var _ | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ =>
        exact absurd (hc_eq ▸ trivial) hc₁c₂_ns
      | xor ls =>
        rw [hc_eq, Term.subterms_xor_eq, Finset.mem_insert, Finset.mem_biUnion] at hwu
        rcases hwu with rfl | ⟨f, hf, hwf⟩
        · rw [← hc_eq]; simp
        · rw [Multiset.mem_toFinset] at hf
          have hnz : c₁c₂ ≠ .name 0 := fun h => hc₁c₂_ns (by rw [h]; trivial)
          have hfm : f ∈ Term.stdFactors 0 c₁c₂ := by
            rw [← Term.mem_factors_iff_mem_stdFactors hc₁c₂_norm hnz, hc_eq]
            exact hf
          rw [hc₁c₂_sf, Finset.mem_insert, Finset.mem_singleton] at hfm
          rcases hfm with rfl | rfl
          · simp only [c₁, Term.subterms_name, Finset.mem_singleton] at hwf; subst hwf; simp [c₁]
          · simp only [c₂, Term.subterms_name, Finset.mem_singleton] at hwf; subst hwf; simp [c₂]
    · simp only [sec, Term.subterms_name, Finset.mem_singleton] at hwu; subst hwu; simp [sec]
    · cases hxy_eq : xy with
      | var _ | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ =>
        exact absurd (hxy_eq ▸ trivial) hxy_ns
      | xor ls =>
        rw [hxy_eq, Term.subterms_xor_eq, Finset.mem_insert, Finset.mem_biUnion] at hwu
        rcases hwu with rfl | ⟨f, hf, hwf⟩
        · rw [← hxy_eq]; simp
        · rw [Multiset.mem_toFinset] at hf
          have hnz : xy ≠ .name 0 := fun h => hxy_ns (by rw [h]; trivial)
          have hfm : f ∈ Term.stdFactors 0 xy := by
            rw [← Term.mem_factors_iff_mem_stdFactors hxy_norm hnz, hxy_eq]
            exact hf
          rw [hxy_sf, Finset.mem_insert, Finset.mem_singleton] at hfm
          rcases hfm with rfl | rfl
          · simp only [vx, Term.subterms_var, Finset.mem_singleton] at hwf; subst hwf; simp [vx]
          · simp only [vy, Term.subterms_var, Finset.mem_singleton] at hwf; subst hwf; simp [vy]
  have hTp_card : T_p.card ≤ 8 := by
    refine (Finset.card_le_card hTp_sub).trans ?_
    have h1 :=
      Finset.card_insert_le (Term.name (V := ℕ) (K := ℕ) 0) {c₁c₂, c₁, c₂, sec, xy, vx, vy}
    have h2 := Finset.card_insert_le c₁c₂ {c₁, c₂, sec, xy, vx, vy}
    have h3 := Finset.card_insert_le c₁ {c₂, sec, xy, vx, vy}
    have h4 := Finset.card_insert_le c₂ {sec, xy, vx, vy}
    have h5 := Finset.card_insert_le sec {xy, vx, vy}
    have h6 := Finset.card_insert_le xy {vx, vy}
    have h7 := Finset.card_insert_le vx {vy}
    have h8 : ({vy} : Finset (Term ℕ ℕ ℕ)).card = 1 := Finset.card_singleton vy
    omega
  have hzapLit_tx : zapLiteral 0 Tset tx = tx := by
    change zapLiteral 0 Tset (Term.nf 0 (.xor (c₁ :: fresh))) = tx
    rw [zapLiteral_nf_xor 0 Tset (c₁ :: fresh)]
    · have hmap : (c₁ :: fresh).map (zapLiteral 0 Tset) = c₁ :: fresh := by
        calc
          (c₁ :: fresh).map (zapLiteral 0 Tset) = (c₁ :: fresh).map id :=
            List.map_congr_left fun u hu => by
              rcases List.mem_cons.mp hu with rfl | hu'
              · simp [c₁]
              · rcases List.mem_map.mp hu' with ⟨i, _, rfl⟩; simp
          _ = c₁ :: fresh := List.map_id _
      rw [hmap]
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact ⟨trivial, Term.isNormalized_name 0 2⟩
      · exact ⟨(hfresh_spec u hu').1, (hfresh_spec u hu').2.2⟩
  have hzapLit_ty : zapLiteral 0 Tset ty = ty := by
    change zapLiteral 0 Tset (Term.nf 0 (.xor (c₂ :: fresh))) = ty
    rw [zapLiteral_nf_xor 0 Tset (c₂ :: fresh)]
    · have hmap : (c₂ :: fresh).map (zapLiteral 0 Tset) = c₂ :: fresh := by
        calc
          (c₂ :: fresh).map (zapLiteral 0 Tset) = (c₂ :: fresh).map id :=
            List.map_congr_left fun u hu => by
              rcases List.mem_cons.mp hu with rfl | hu'
              · simp [c₂]
              · rcases List.mem_map.mp hu' with ⟨i, _, rfl⟩; simp
          _ = c₂ :: fresh := List.map_id _
      rw [hmap]
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact ⟨trivial, Term.isNormalized_name 0 3⟩
      · exact ⟨(hfresh_spec u hu').1, (hfresh_spec u hu').2.2⟩
  have hzapLit_c₁c₂ : zapLiteral 0 Tset c₁c₂ = c₁c₂ := by
    change zapLiteral 0 Tset (Term.nf 0 (.xor [c₁, c₂])) = c₁c₂
    rw [zapLiteral_nf_xor 0 Tset [c₁, c₂]]
    · simp only [List.map_cons, List.map_nil, c₁, c₂, zapLiteral_name]; rfl
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact ⟨trivial, Term.isNormalized_name 0 2⟩
      · exact ⟨trivial, Term.isNormalized_name 0 3⟩
  have hvx_C : vx ∈ T_p := by
    have hxyC : xy ∈ T_p := stepTerms_subset_constSet _ _ _ _ _
      (mem_stepTerms.mpr ⟨(xy, xy), List.mem_cons_self, Or.inl rfl⟩)
    exact mem_constSet_trans hxyC (Term.var_mem_subterms_of_mem_vars (by rw [hxy_vars]; simp))
  have htx_Z : tx ∈ Z := by
    refine Finset.mem_image.mpr ⟨tx, Subst.mem_nfApplySet.mpr ⟨vx, hvx_C, ?_⟩, hzapLit_tx⟩
    simp [σ, vx, htx_norm.nf_eq]
  have hfresh_sub_tx : ∀ i < n, Term.name (4 + i) ∈ Term.subterms idKey tx := by
    intro i hi
    have htx_nz : tx ≠ .name 0 := fun h => htx_ns (by rw [h]; trivial)
    have hmem : Term.name (4 + i) ∈ Term.stdFactors 0 tx := by
      rw [htx_sf]
      exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
    exact Term.factor_mem_subterms
      ((Term.mem_factors_iff_mem_stdFactors (Term.isNormalized_nf 0 _) htx_nz).mpr hmem)
  have h4_not_Z : Term.name 4 ∉ Z := by
    intro h4Z
    rcases Finset.mem_image.mp h4Z with ⟨v, hv, hv4⟩
    rcases Subst.mem_nfApplySet.mp hv with ⟨u, huC, rfl⟩
    have hu8 := hTp_sub huC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu8
    rcases hu8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp at hv4
    · rw [σ.apply_eq_self_of_isGround hc₁c₂_ground,
        (Term.isNormalized_nf 0 (.xor [c₁, c₂])).nf_eq, hzapLit_c₁c₂] at hv4
      exact hc₁c₂_ns (by rw [hv4]; trivial)
    · simp [c₁] at hv4
    · simp [c₂] at hv4
    · simp [sec] at hv4
    · rw [hxy_sigma, hzapLit_c₁c₂] at hv4
      exact hc₁c₂_ns (by rw [hv4]; trivial)
    · have h0 : Term.nf 0 (σ.apply vx) = tx := by simp [σ, vx, htx_norm.nf_eq]
      rw [h0, hzapLit_tx] at hv4
      exact htx_ns (by rw [hv4]; trivial)
    · have h1 : Term.nf 0 (σ.apply vy) = ty := by simp [σ, vy, hty_norm.nf_eq]
      rw [h1, hzapLit_ty] at hv4
      exact hty_ns (by rw [hv4]; trivial)
  have hdag_ge : n ≤ (smallSubstLiteral 0 Tset σ).dagSize idKey := by
    rw [Subst.dagSize_eq]
    have himg_sub : (Finset.range n).image (fun i => Term.name (V := ℕ) (K := ℕ) (4 + i)) ⊆
        Term.subtermsSet idKey
          ((smallSubstLiteral 0 Tset σ).dom.image (smallSubstLiteral 0 Tset σ).toFun) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
      refine Term.mem_subtermsSet.mpr ⟨tx, ?_, hfresh_sub_tx i (Finset.mem_range.mp hi)⟩
      refine Finset.mem_image.mpr ⟨0, ?_, ?_⟩
      · rw [smallSubstLiteral_dom]; simp [σ]
      · rw [smallSubstLiteral_toFun_of_mem (by simp [σ])]
        simpa [σ] using hzapLit_tx
    have hinj :
        Set.InjOn (fun i : ℕ => Term.name (V := ℕ) (K := ℕ) (4 + i)) (Finset.range n) := by
      intro i _ j _ h; simp only [Term.name.injEq] at h; omega
    calc
      n = (Finset.range n).card := (Finset.card_range n).symm
      _ = ((Finset.range n).image (fun i => Term.name (V := ℕ) (K := ℕ) (4 + i))).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Term.subtermsSet idKey
            ((smallSubstLiteral 0 Tset σ).dom.image (smallSubstLiteral 0 Tset σ).toFun)).card :=
            Finset.card_le_card himg_sub
  have hdag_σ : n ≤ σ.dagSize idKey := by
    rw [Subst.dagSize_eq]
    have himg_sub : (Finset.range n).image (fun i => Term.name (V := ℕ) (K := ℕ) (4 + i)) ⊆
        Term.subtermsSet idKey (σ.dom.image σ.toFun) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
      refine Term.mem_subtermsSet.mpr ⟨tx, ?_, hfresh_sub_tx i (Finset.mem_range.mp hi)⟩
      exact Finset.mem_image.mpr ⟨0, by simp [σ], by simp [σ]⟩
    have hinj :
        Set.InjOn (fun i : ℕ => Term.name (V := ℕ) (K := ℕ) (4 + i)) (Finset.range n) := by
      intro i _ j _ h; simp only [Term.name.injEq] at h; omega
    calc
      n = (Finset.range n).card := (Finset.card_range n).symm
      _ = ((Finset.range n).image (fun i => Term.name (V := ℕ) (K := ℕ) (4 + i))).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Term.subtermsSet idKey (σ.dom.image σ.toFun)).card := Finset.card_le_card himg_sub
  refine ⟨prot, sessions, ξ, σ, hprot, hatk, Finset.mem_insert_self _ _, hTp_card,
    ⟨tx, htx_Z, hfresh_sub_tx 0 (by omega), h4_not_Z⟩, hdag_ge, hdag_σ⟩

/-- **Counterexample to literal Lemma `lem:stzapnfintsub`** (`main.tex:728–730`): under literal
`zapLiteral` (which does not zap untyped atomic names), there is a well-formed protocol with
`0 ∈ X₀` and a valid 1-bounded attack `(ξ, σ)` such that `zapLiteral(nf(T_p σ))` is **not** closed
under subterms (`a₀ ∈ st(u) \ zapLiteral(nf(T_p σ))`). -/
theorem counterexample_lem_stzapnfintsub_literal :
    ∃ (prot : Protocol ℕ ℕ ℕ) (sessions : Fin 1 → Session ℕ ℕ ℕ)
      (ξ : List (Term ℕ ℕ ℕ × Term ℕ ℕ ℕ)) (σ : Subst ℕ ℕ ℕ),
      prot.WellFormed 0 (Function.Embedding.refl ℕ) ∧
      IsAttackOfSessions 0 (Function.Embedding.refl ℕ) 1 prot sessions ξ σ ∧
      Term.name 0 ∈ prot.initKnowledge ∧
      let T_p := constSet (Function.Embedding.refl ℕ) 1 prot sessions ξ
      let Tset := typedSet 0 (Function.Embedding.refl ℕ) 1 prot sessions ξ σ
      let Z := (σ.nfApplySet 0 T_p).image (zapLiteral 0 Tset)
      ∃ u ∈ Z, ¬ (Term.subterms (Function.Embedding.refl ℕ) u ⊆ Z) := by
  rcases literal_zap_counterexample_family 1 le_rfl with
    ⟨prot, sessions, ξ, σ, hprot, hatk, h0, _, ⟨u, huZ, h4u, h4notZ⟩, _, _⟩
  exact ⟨prot, sessions, ξ, σ, hprot, hatk, h0, u, huZ, fun hsub => h4notZ (hsub h4u)⟩

/-- **Counterexample to literal Theorem `thm:vintsub-small`** (`main.tex:745–747`): under literal
`zapLiteral`, for every `M : ℕ` there is a well-formed protocol with `0 ∈ X₀` and a valid
1-bounded attack `(ξ, σ)` whose literal small substitution satisfies `‖σ*_lit‖ ≥ |T_p| + M`
(so `‖σ*_lit‖` cannot be bounded by any function of `|T_p|` alone). -/
theorem counterexample_thm_vintsub_small_literal (M : ℕ) :
    ∃ (prot : Protocol ℕ ℕ ℕ) (sessions : Fin 1 → Session ℕ ℕ ℕ)
      (ξ : List (Term ℕ ℕ ℕ × Term ℕ ℕ ℕ)) (σ : Subst ℕ ℕ ℕ),
      prot.WellFormed 0 (Function.Embedding.refl ℕ) ∧
      IsAttackOfSessions 0 (Function.Embedding.refl ℕ) 1 prot sessions ξ σ ∧
      Term.name 0 ∈ prot.initKnowledge ∧
      let Tset := typedSet 0 (Function.Embedding.refl ℕ) 1 prot sessions ξ σ
      (constSet (Function.Embedding.refl ℕ) 1 prot sessions ξ).card + M ≤
        (smallSubstLiteral 0 Tset σ).dagSize (Function.Embedding.refl ℕ) := by
  rcases literal_zap_counterexample_family (M + 8) (by omega) with
    ⟨prot, sessions, ξ, σ, hprot, hatk, h0, hcard, _, hdag, _⟩
  exact ⟨prot, sessions, ξ, σ, hprot, hatk, h0, by omega⟩

end LiteralZapCounterexamples

/-! ### Non-degenerate joint non-vacuity witness for repaired `smallSubst` -/

section NonVacuityWitness

/-- Concrete non-degenerate joint witness: a well-formed protocol with `0 ∈ X₀`, a valid
1-bounded attack `(ξ, σ)` whose original intruder substitution has `‖σ‖ ≥ 10 > 8 ≥ |T_p|`,
such that the repaired small substitution `σ*` preserves the attack (`IsAttackOfSessions`) AND
strictly shrinks the substitution to `‖σ*‖ ≤ |T_p|`. -/
theorem non_vacuity_smallSubst_attack_shrinks :
    ∃ (prot : Protocol ℕ ℕ ℕ) (sessions : Fin 1 → Session ℕ ℕ ℕ)
      (ξ : List (Term ℕ ℕ ℕ × Term ℕ ℕ ℕ)) (σ : Subst ℕ ℕ ℕ),
      prot.WellFormed 0 (Function.Embedding.refl ℕ) ∧
      IsAttackOfSessions 0 (Function.Embedding.refl ℕ) 1 prot sessions ξ σ ∧
      let Tset := typedSet 0 (Function.Embedding.refl ℕ) 1 prot sessions ξ σ
      IsAttackOfSessions 0 (Function.Embedding.refl ℕ) 1 prot sessions ξ
        (smallSubst 0 Tset σ) ∧
      (smallSubst 0 Tset σ).dagSize (Function.Embedding.refl ℕ) ≤
        (constSet (Function.Embedding.refl ℕ) 1 prot sessions ξ).card ∧
      (constSet (Function.Embedding.refl ℕ) 1 prot sessions ξ).card <
        σ.dagSize (Function.Embedding.refl ℕ) := by
  rcases literal_zap_counterexample_family 10 (by omega) with
    ⟨prot, sessions, ξ, σ, hprot, hatk, _, hcard, _, _, hdag_σ⟩
  exact ⟨prot, sessions, ξ, σ, hprot, hatk, smallSubst_isAttackOfSessions hprot hatk,
    thm_vintsub_small hprot hatk.1, by omega⟩

end NonVacuityWitness

end Papers.arxiv_2506_24072
