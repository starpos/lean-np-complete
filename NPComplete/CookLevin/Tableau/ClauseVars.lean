module

public import NPComplete.CookLevin.Tableau.ClauseBuilders

/-!
Clause constructors are shared by tableau range certificates and executable
clause shape certificates, so their variable predicate preservation belongs
in a common module independent of both developments.
-/

@[expose] public section

namespace NPComplete.CookLevin

/-- Every variable occurring in a clause list satisfies `P`. -/
def ClausesVarsSat (P : ℕ → Prop) (cs : List Clause) : Prop :=
  ∀ c ∈ cs, ∀ l ∈ c.lits, P l.var

lemma clausesVarsSat_nil {P : ℕ → Prop} : ClausesVarsSat P [] := by
  intro c hc; simp at hc

lemma clausesVarsSat_append {P : ℕ → Prop} {xs ys : List Clause}
    (hx : ClausesVarsSat P xs) (hy : ClausesVarsSat P ys) :
    ClausesVarsSat P (xs ++ ys) := by
  intro c hc l hl
  rcases List.mem_append.mp hc with h | h
  · exact hx c h l hl
  · exact hy c h l hl

lemma clausesVarsSat_cons {P : ℕ → Prop} {c : Clause} {cs : List Clause}
    (hc : ∀ l ∈ c.lits, P l.var) (hcs : ClausesVarsSat P cs) :
    ClausesVarsSat P (c :: cs) := by
  intro d hd l hl
  rcases List.mem_cons.mp hd with rfl | h
  · exact hc l hl
  · exact hcs d h l hl

lemma clausesVarsSat_flatMap {P : ℕ → Prop} {α : Type} {l : List α}
    {f : α → List Clause} (h : ∀ a ∈ l, ClausesVarsSat P (f a)) :
    ClausesVarsSat P (l.flatMap f) := by
  intro c hc lit hlit
  obtain ⟨a, ha, hca⟩ := List.mem_flatMap.mp hc
  exact h a ha c hca lit hlit

lemma clausesVarsSat_atLeastOne {P : ℕ → Prop} {vs : List ℕ}
    (h : ∀ v ∈ vs, P v) : ∀ l ∈ (atLeastOne vs).lits, P l.var := by
  intro l hl
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (by simpa [atLeastOne] using hl)
  exact h v hv

lemma clausesVarsSat_atMostOne {P : ℕ → Prop} {vs : List ℕ}
    (h : ∀ v ∈ vs, P v) : ClausesVarsSat P (atMostOne vs) := by
  induction vs with
  | nil => intro c hc; simp [atMostOne] at hc
  | cons v vs ih =>
      intro c hc l hl
      rw [atMostOne_cons] at hc
      rcases List.mem_append.mp hc with hc' | hc'
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc'
        rcases (by simpa using hl :
            l = NPComplete.SAT.Literal.neg v ∨
            l = NPComplete.SAT.Literal.neg w) with rfl | rfl
        · exact h v (by simp)
        · exact h w (by simp [hw])
      · exact ih (fun x hx => h x (by simp [hx])) c hc' l hl

lemma clausesVarsSat_exactlyOne {P : ℕ → Prop} {vs : List ℕ}
    (h : ∀ v ∈ vs, P v) : ClausesVarsSat P (exactlyOne vs) :=
  clausesVarsSat_cons (clausesVarsSat_atLeastOne h) (clausesVarsSat_atMostOne h)

/-! ### Per-constructor variable certificates

Each clause constructor only ever mentions the variables it was given, so
its certificate is a direct case split on `Clause.lits` membership. -/

lemma unitPos_vars {P : ℕ → Prop} {a : ℕ} (ha : P a) :
    ∀ l ∈ (unitPos a).lits, P l.var := by
  intro l hl
  simp [unitPos] at hl
  subst hl
  exact ha

lemma forbid3_vars {P : ℕ → Prop} {a b c : ℕ} (ha : P a) (hb : P b) (hc : P c) :
    ∀ l ∈ (forbid3 a b c).lits, P l.var := by
  intro l hl
  simp only [forbid3, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

lemma imply2_vars {P : ℕ → Prop} {a b d : ℕ} (ha : P a) (hb : P b) (hd : P d) :
    ∀ l ∈ (imply2 a b d).lits, P l.var := by
  intro l hl
  simp only [imply2, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hd

lemma imply3_vars {P : ℕ → Prop} {a b c d : ℕ} (ha : P a) (hb : P b) (hc : P c) (hd : P d) :
    ∀ l ∈ (imply3 a b c d).lits, P l.var := by
  intro l hl
  simp only [imply3, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc
  · exact hd

lemma implyPos_vars {P : ℕ → Prop} {a b : ℕ} (ha : P a) (hb : P b) :
    ∀ l ∈ (implyPos a b).lits, P l.var := by
  intro l hl
  simp only [implyPos, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact ha
  · exact hb

end NPComplete.CookLevin
