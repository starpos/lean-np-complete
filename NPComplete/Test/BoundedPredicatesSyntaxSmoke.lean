module

public import NPComplete

/-! Exercise the syntax rules through the public library entry point. -/

@[expose] public section

namespace NPComplete.Test

open NPComplete.RAMToTM NPComplete.BoundedWhile

example (B : ℕ) (σ : Store) (n : ℕ) :
    ExprBoundedIn B σ (.const n) ↔ n ≤ B := exprBoundedIn_const_iff B σ n

example (B : ℕ) (σ : Store) (r : ℕ) :
    ExprBoundedIn B σ (.reg r) ↔ r ≤ B := exprBoundedIn_reg_iff B σ r

example (B : ℕ) (σ : Store) (e : Expr) :
    ExprBoundedIn B σ (.regInd e) ↔ ExprBoundedIn B σ e ∧ e.eval σ ≤ B :=
  exprBoundedIn_regInd_iff B σ e

example (B : ℕ) (σ : Store) (a b : Expr) :
    ExprBoundedIn B σ (.add a b) ↔
      ExprBoundedIn B σ a ∧ ExprBoundedIn B σ b ∧ a.eval σ + b.eval σ ≤ B :=
  exprBoundedIn_add_iff B σ a b

example (B : ℕ) (σ : Store) (a b : Expr) :
    ExprBoundedIn B σ (.sub a b) ↔
      ExprBoundedIn B σ a ∧ ExprBoundedIn B σ b ∧ a.eval σ ≤ B :=
  exprBoundedIn_sub_iff B σ a b

example (B : ℕ) (σ : Store) (a b : Expr) :
    ExprBoundedIn B σ (.mul a b) ↔
      ExprBoundedIn B σ a ∧ ExprBoundedIn B σ b ∧ a.eval σ * b.eval σ ≤ B :=
  exprBoundedIn_mul_iff B σ a b

example (B : ℕ) (σ : Store) (a b : Expr) :
    ExprBoundedIn B σ (.lt a b) ↔ ExprBoundedIn B σ a ∧ ExprBoundedIn B σ b :=
  exprBoundedIn_lt_iff B σ a b

example (B : ℕ) (σ : Store) (a b : Expr) :
    ExprBoundedIn B σ (.eq a b) ↔ ExprBoundedIn B σ a ∧ ExprBoundedIn B σ b :=
  exprBoundedIn_eq_iff B σ a b

example (B : ℕ) (σ : Store) : ProgramBoundedIn B σ .skip ↔ True :=
  programBoundedIn_skip_iff B σ

example (B : ℕ) (σ : Store) (xs : List ℕ) (r : ℕ) (p : Program) :
    ProgramBoundedIn B σ (.scanList xs r p) ↔ True :=
  programBoundedIn_scanList_iff B σ xs r p

example (B : ℕ) (σ : Store) (xs : List (ℕ × ℕ)) (k v : ℕ) :
    ProgramBoundedIn B σ (.lookup xs k v) ↔ True :=
  programBoundedIn_lookup_iff B σ xs k v

example : ScanFree .skip ↔ True := scanFree_skip_iff

example (r : ℕ) (e : Expr) : ScanFree (.assign r e) ↔ True := scanFree_assign_iff r e

example (a v : Expr) : ScanFree (.assignInd a v) ↔ True := scanFree_assignInd_iff a v

example (p q : Program) : ScanFree (.seq p q) ↔ ScanFree p ∧ ScanFree q :=
  scanFree_seq_iff p q

example (e : Expr) (t f : Program) :
    ScanFree (.ifNZ e t f) ↔ ScanFree t ∧ ScanFree f := scanFree_ifNZ_iff e t f

example (e : Expr) (p : Program) : ScanFree (.forN e p) ↔ ScanFree p := scanFree_forN_iff e p

example (xs : List ℕ) (r : ℕ) (p : Program) : ScanFree (.scanList xs r p) ↔ False :=
  scanFree_scanList_iff xs r p

example (xs : List (ℕ × ℕ)) (k v : ℕ) : ScanFree (.lookup xs k v) ↔ False :=
  scanFree_lookup_iff xs k v

example : ScanFree (.seq (.assign 0 (.const 1)) .skip) := by
  simp only [scanFree_seq_iff, scanFree_assign_iff, scanFree_skip_iff, true_and]

example (B : ℕ) (σ : Store) :
    ProgramBoundedIn B σ (.seq (.assign 0 (.const 1)) .skip) ↔ 0 ≤ B ∧ 1 ≤ B := by
  simp only [programBoundedIn_seq_iff, programBoundedIn_assign_iff, programBoundedIn_skip_iff,
    exprBoundedIn_const_iff, and_true]

example (B : ℕ) (σ : Store) :
    ExprBoundedIn B σ (.lt (.const 1) (.reg 0)) ↔ 1 ≤ B ∧ 0 ≤ B := by
  simp only [exprBoundedIn_lt_iff, exprBoundedIn_const_iff, exprBoundedIn_reg_iff]

end NPComplete.Test
