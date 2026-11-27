.. _negation_normalize:

Normal form for negations
-------------------------

.. _negation_normalize_intro:

Example
~~~~~~~

An important family of logical equivalences allows us to "push" negations inwards in a logical
statement.  For example, we proved a rule for negating :math:`\exists` in
:numref:`Example %s <quantifier_logical_equivalence>` (that :math:`\lnot\exists x, P(x)` is
logically equivalent to :math:`\forall x, \lnot P(x)`), and a rule for negating :math:`\lor` in the
exercises to :numref:`Section %s <logical_equivalence>` (that :math:`\lnot(P \lor Q)` is
logically equivalent to :math:`\lnot P \land \lnot Q`).

Let's do one more of this form, a rule for negating :math:`\land`.  This one requires the use of
the law of the excluded middle.  I have done the first half and left the second half for you.

.. admonition:: Problem

   Show that :math:`\lnot(P \land Q)` is logically equivalent to :math:`\lnot P \lor \lnot Q`.

.. code-block:: lean

   example (P Q : Prop) : ¬ (P ∧ Q) ↔ (¬ P ∨ ¬ Q) := by
     constructor
     · intro h
       by_cases hP : P
       · right
         intro hQ
         have hPQ : P ∧ Q
         · constructor
           · apply hP
           · apply hQ
         contradiction
       · left
         apply hP
     · sorry

Here is the full set of rules, together with their Lean lemma names.  The remaining proofs have been
left for the exercises to this section.

.. _negation_rule_table:

.. list-table:: Logical equivalences for negations
   :widths: 8 20 20 20 32
   :header-rows: 1

   * - Operation
     - Negation-outward
     - Negation-inward
     - Lean name
     - Proof
   * - :math:`\lnot`
     - :math:`\lnot(\lnot P)`
     - :math:`P`
     - ``not_not``
     - :numref:`Exercises %s <negation_normalize_exercises>`
   * - :math:`\lor`
     - :math:`\lnot(P \lor Q)`
     - :math:`\lnot P \land \lnot Q`
     - ``not_or``
     - :numref:`Exercises %s <logical_equivalence_exercises>`
   * - :math:`\land`
     - :math:`\lnot(P \land Q)`
     - :math:`\lnot P \lor \lnot Q`
     - ``not_and_or``
     - :numref:`Example %s <negation_normalize_intro>`
   * - :math:`\to`
     - :math:`\lnot(P \to Q)`
     - :math:`P \land \lnot Q`
     - ``not_imp``
     - :numref:`Exercises %s <negation_normalize_exercises>`
   * - :math:`\exists`
     - :math:`\lnot(\exists x, P(x))`
     - :math:`\forall x, \lnot P(x)`
     - ``not_exists``
     - :numref:`Example %s <quantifier_logical_equivalence>`
   * - :math:`\forall`
     - :math:`\lnot(\forall x, P(x))`
     - :math:`\exists x, \lnot P(x)`
     - ``not_forall``
     - :numref:`Exercises %s <negation_normalize_exercises>`

Example
~~~~~~~

By applying these rules in sequence, any mathematical statement can be brought to a form with
"negations on the inside".  This is generally the most convenient form for proofs (compare the
relative awkwardness of the contradiction proofs in :numref:`Section %s <contradiction_hyp>` and
:numref:`Section %s <contradiction>` with the proofs in earlier sections).

Here is an example of this process.

.. admonition:: Problem

   Show that :math:`\lnot(\forall m :\mathbb{Z}, m\ne 2 \to \exists n:\mathbb{Z},n^2 = m)` is
   logically equivalent to
   :math:`\exists m :\mathbb{Z},  m\ne 2\land \forall n :\mathbb{Z},n^2 \ne m`.

We can prove this in Lean with a calculation using the ``rel`` tactic, rewriting at each step by
one of the rules in :numref:`Table %s <negation_rule_table>`.

.. code-block:: lean

   example :
       ¬(∀ m : ℤ, m ≠ 2 → ∃ n : ℤ, n ^ 2 = m) ↔ ∃ m : ℤ, m ≠ 2 ∧ ∀ n : ℤ, n ^ 2 ≠ m :=
     calc ¬(∀ m : ℤ, m ≠ 2 → ∃ n : ℤ, n ^ 2 = m)
         ↔ ∃ m : ℤ, ¬(m ≠ 2 → ∃ n : ℤ, n ^ 2 = m) := by rel [not_forall]
       _ ↔ ∃ m : ℤ, m ≠ 2 ∧ ¬(∃ n : ℤ, n ^ 2 = m) := by rel [not_imp]
       _ ↔ ∃ m : ℤ, m ≠ 2 ∧ ∀ n : ℤ, n ^ 2 ≠ m := by rel [not_exists]

Example
~~~~~~~

Try it yourself!

.. admonition:: Problem

   Show that :math:`\lnot(\forall n :\mathbb{Z}, \exists m : \mathbb{Z}, n^2 < m < (n+1)^2)` is
   logically equivalent to
   :math:`\exists n :\mathbb{Z}, \forall m : \mathbb{Z}, n^2 \geq m \lor m \geq (n+1)^2`.

In this problem, in addition to the rules from :numref:`Table %s <negation_rule_table>`, you'll need
to use the lemma ``not_lt`` to convert the negation of a :math:`<` to a :math:`\geq`.

Also notice that :math:`n^2 < m < (n+1)^2` is shorthand for :math:`n^2 < m \land m < (n+1)^2`.
We have encountered this point before, in :numref:`Example %s <shorthand>`.

.. code-block:: lean

   example : ¬(∀ n : ℤ, ∃ m : ℤ, n ^ 2 < m ∧ m < (n + 1) ^ 2)
       ↔ ∃ n : ℤ, ∀ m : ℤ, n ^ 2 ≥ m ∨ m ≥ (n + 1) ^ 2 :=
     sorry

Example
~~~~~~~

This process is clearly very formulaic.  You should learn to do it in your head.
And as usual, when a proof process is formulaic, there is a Lean tactic to do it for us.  The tactic
is called ``push_neg``.  Here it is, with output, on the last two examples:

.. code-block:: lean

   #push_neg ¬(∀ m : ℤ, m ≠ 2 → ∃ n : ℤ, n ^ 2 = m)
     -- ∃ m : ℤ, m ≠ 2 ∧ ∀ (n : ℤ), n ^ 2 ≠ m

   #push_neg ¬(∀ n : ℤ, ∃ m : ℤ, n ^ 2 < m ∧ m < (n + 1) ^ 2)
     -- ∃ n : ℤ, ∀ m : ℤ, m ≤ n ^ 2 ∨ (n + 1) ^ 2 ≤ m

Work out the following negations in your head, then check your work using the Lean output.

.. code-block:: lean

   #push_neg ¬(∃ m n : ℤ, ∀ t : ℝ, m < t ∧ t < n)
   #push_neg ¬(∀ a : ℕ, ∃ x y : ℕ, x * y ∣ a → x ∣ a ∧ y ∣ a)
   #push_neg ¬(∀ m : ℤ, m ≠ 2 → ∃ n : ℤ, n ^ 2 = m)

There are more exercises of this style at the end of the section.

Example
~~~~~~~

Let's show how the process of pushing negations inwards is useful in regular proofs.  We return to
the problem from :numref:`Example %s <sq_ne_two'>`.

.. admonition:: Problem

   Show that there does not exist a natural number :math:`n`, such that :math:`n^2=2`.

At the time, we observed that the solution to this problem seemed very similar to that of
:numref:`Example %s <sq_ne_two>`.

.. admonition:: Problem

   Let :math:`n` be any natural number.  Show that :math:`n ^ 2 \ne 2`.

Now we can understand why: the statements of the two problems are
logically equivalent!   The mathematical ideas in the two solutions are the same, but
:numref:`Example %s <sq_ne_two>`'s solution is conceptually simpler because it doesn't involve a
contradiction.  We can give a more comprehensible solution to
:numref:`Example %s <sq_ne_two'>` by re-stating it in the form :numref:`Example %s <sq_ne_two>`
and then writing out :numref:`Example %s <sq_ne_two>`'s solution.

.. admonition:: Solution

   It suffices to prove that for any natural number :math:`n`, we have :math:`n ^ 2 \ne 2`.

   We consider separately the cases :math:`n \le 1` and :math:`2 \le n`.

   **Case 1** (:math:`n \le 1`):  It suffices to prove that :math:`n ^ 2 < 2`.  Indeed,

   .. math::

      n ^ 2 & \le 1 ^ 2\\
      &<2.

   **Case 2** (:math:`2 \le n`):  It suffices to prove that :math:`n ^ 2 > 2`.  Indeed,

   .. math::

      2 &< 2 ^ 2\\
      & \le n ^ 2.

Here's how this looks in Lean.  I left a bit for you.

.. code-block:: lean

   example : ¬ (∃ n : ℕ, n ^ 2 = 2) := by
     push_neg
     intro n
     have hn := le_or_succ_le n 1
     obtain hn | hn := hn
     · apply ne_of_lt
       calc
         n ^ 2 ≤ 1 ^ 2 := by rel [hn]
         _ < 2 := by numbers
     · sorry

.. _negation_normalize_exercises:

Exercises
~~~~~~~~~

1. Show that :math:`\lnot(\lnot P)` is logically equivalent to :math:`P`.

   The point of this exercise is that you are proving the lemma ``not_not``, from
   :numref:`Table %s <negation_rule_table>`.  So don't use that lemma or the tactic ``push_neg``
   which depends on it; instead prove this from scratch.  You will need to use the law of the
   excluded middle.

   .. code-block:: lean

      example (P : Prop) : ¬ (¬ P) ↔ P := by
        sorry

2. Prove that :math:`\lnot(P \to Q)` is logically equivalent to :math:`P \land \lnot Q`.

   The point of this exercise is that you are proving the lemma ``not_imp``, from
   :numref:`Table %s <negation_rule_table>`.  So don't use that lemma or the tactic ``push_neg``
   which depends on it; instead prove this from scratch.  You will need to use the law of the
   excluded middle.

   .. code-block:: lean

      example (P Q : Prop) : ¬ (P → Q) ↔ (P ∧ ¬ Q) := by
        sorry

3. Show that :math:`\lnot\forall x, P(x)` is logically equivalent to :math:`\exists x, \lnot P(x)`.

   The point of this exercise is that you are proving the lemma ``not_forall``, from
   :numref:`Table %s <negation_rule_table>`.  So don't use that lemma or the tactic ``push_neg``
   which depends on it; instead prove this from scratch.  You will need to use the law of the
   excluded middle.

   .. code-block:: lean

      example (P : α → Prop) : ¬ (∀ x, P x) ↔ ∃ x, ¬ P x := by
        sorry

4. Show step by step using the rules in :numref:`Table %s <negation_rule_table>` that
   :math:`\lnot(\forall a b :\mathbb{Z}, ab=1 \to a = 1 \lor b = 1)` is logically equivalent to
   :math:`\exists a b :\mathbb{Z},  ab = 1\land a \ne 1 \land b \ne 1`.

   .. code-block:: lean

      example : (¬ ∀ a b : ℤ, a * b = 1 → a = 1 ∨ b = 1)
          ↔ ∃ a b : ℤ, a * b = 1 ∧ a ≠ 1 ∧ b ≠ 1 :=
        sorry

5. Show step by step using the rules in :numref:`Table %s <negation_rule_table>` that
   :math:`\lnot(\exists x:\mathbb{R},\forall y:\mathbb{R}, y \le x)`
   is logically equivalent to
   :math:`\forall x:\mathbb{R},\exists y:\mathbb{R}, y > x`.

   .. code-block:: lean

      example : (¬ ∃ x : ℝ, ∀ y : ℝ, y ≤ x) ↔ (∀ x : ℝ, ∃ y : ℝ, y > x) :=
        sorry

6. Show step by step using the rules in :numref:`Table %s <negation_rule_table>` that
   :math:`\lnot(\exists m:\mathbb{Z},\forall n:\mathbb{Z},m=n+5)`
   is logically equivalent to
   :math:`\forall m:\mathbb{Z},\exists n:\mathbb{Z},m\ne n+5`.

   .. code-block:: lean

      example : ¬ (∃ m : ℤ, ∀ n : ℤ, m = n + 5) ↔ ∀ m : ℤ, ∃ n : ℤ, m ≠ n + 5 :=
        sorry

7. Work out the following negations in your head, then check your work using the Lean output.

   .. code-block:: lean

      #push_neg ¬(∀ n : ℕ, n > 0 → ∃ k l : ℕ, k < n ∧ l < n ∧ k ≠ l)
      #push_neg ¬(∀ m : ℤ, m ≠ 2 → ∃ n : ℤ, n ^ 2 = m)
      #push_neg ¬(∃ x : ℝ, ∀ y : ℝ, ∃ m : ℤ, x < y * m ∧ y * m < m)
      #push_neg ¬(∃ x : ℝ, ∀ q : ℝ, q > x → ∃ m : ℕ, q ^ m > x)

8. Show that it is not true that for all real numbers :math:`x`, we have :math:`x^2\geq x`.

   (We solved this already in :numref:`Example %s <contradiction_ex1>`, but this time, give a proof
   which begins with ``push_neg``.)

   .. code-block:: lean

      example : ¬ (∀ x : ℝ, x ^ 2 ≥ x) := by
        push_neg
        sorry

9. Show that there does not exist a real number :math:`t`, such that :math:`t \le 4` and
   :math:`t\geq 5`.

   (We solved this already in the exercises to :numref:`Section %s <contradiction>`, but this time,
   give a proof which begins with ``push_neg``.)

   .. code-block:: lean

      example : ¬ (∃ t : ℝ, t ≤ 4 ∧ t ≥ 5) := by
        push_neg
        sorry

10. Show that 7 is not even.

    (We solved this already in the exercises to :numref:`Section %s <contradiction>`, but this time,
    give a proof which begins with ``push_neg``.)

    .. code-block:: lean

       example : ¬ Int.Even 7 := by
         dsimp [Int.Even]
         push_neg
         sorry

11. Let :math:`p` and :math:`k` be natural numbers, with :math:`k\ne 1`, :math:`k\ne p`, and
    :math:`k\mid p`.  Show that :math:`p` is not prime.

    (We solved this already in :numref:`Example %s <not_prime_proof>`, but this time, give a proof
    which begins with ``push_neg``.)

    .. code-block:: lean

       example {p : ℕ} (k : ℕ) (hk1 : k ≠ 1) (hkp : k ≠ p) (hk : k ∣ p) : ¬ Prime p := by
         dsimp [Prime]
         push_neg
         sorry

12. Show that it is not true that there exists an integer :math:`a`,
    such that for all integers :math:`n`, :math:`2a^3 \ge na+7`.

    Suggested structure: Start your proof by negation-normalizing.

    You might find it interesting to compare this fact with Exercise 8 in
    :numref:`Section %s <exists>`.  How is it possible that this statement is false and that one is
    true?

    .. code-block:: lean

       example : ¬ ∃ a : ℤ, ∀ n : ℤ, 2 * a ^ 3 ≥ n * a + 7 := by
         sorry

13. Let :math:`p \geq 2` be a natural number which is not prime.  Show that there exists a natural
    number :math:`2 \le m < p` which is a factor of :math:`p`.

    We record this lemma for future use under the name ``exists_factor_of_not_prime``.

    Suggested structure:  Set up an intermediate goal that it is not true that any natural number
    :math:`2 \le m < p` is
    not a factor of :math:`p`, and prove it by contradiction using the lemma ``prime_test`` from
    :numref:`Example %s <prime_test>`. Then negation-normalize that result.

    .. code-block:: lean

       example {p : ℕ} (hp : ¬ Prime p) (hp2 : 2 ≤ p) : ∃ m, 2 ≤ m ∧ m < p ∧ m ∣ p := by
         have H : ¬ (∀ (m : ℕ), 2 ≤ m → m < p → ¬m ∣ p)
         · intro H
           sorry
         sorry
