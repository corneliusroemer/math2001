.. _forall_implies:

"For all" and implication
-------------------------

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`a` be a real number and suppose that for all real numbers :math:`x`,
   it is true that :math:`a\le x^2-2x`.  Show that :math:`a\le -1`.

.. figure:: /_static/04_logic_01_parabola.png
   :width: 320.0px
   :height: 320.0px
   :align: center

   The parabola :math:`y= x^2-2x`.

Specifying that a formula or predicate is meant to be true for all values of a variable :math:`x`,
like we did with :math:`a\le x^2-2x` in the above problem, is called *universally quantifying* over
the variable :math:`x`.  It is expressed symbolically as ``∀``.

To use a hypothesis with a universal quantifier, you may want to "specialize" its use to
one particular variable. For example, in the solution below, we use the special case of the
hypothesis in which :math:`x` is set to 1.

.. admonition:: Solution

   .. math::

      a &\le  1 ^ 2 - 2 \cdot 1 \\
      &= -1.

In Lean, perform this specialization using the ``apply`` tactic.

.. code-block:: lean

   example {a : ℝ} (h : ∀ x, a ≤ x ^ 2 - 2 * x) : a ≤ -1 :=
     calc
       a ≤ 1 ^ 2 - 2 * 1 := by apply h
       _ = -1 := by numbers

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`n` be a natural number which is a factor of every natural number :math:`m`.  Show that
   :math:`n=1`.

.. admonition:: Solution

   Since :math:`n` is a factor of every natural number, it is a factor of :math:`1`.  Also notice
   that :math:`1` is positive. So we can invoke the size bounds on factors discussed in
   :numref:`Example %s <dvd_bd_1>` and :numref:`Example %s <dvd_bd_2>`: :math:`n\le 1` and
   :math:`1 \le n`.  Therefore :math:`n=1`.

For the Lean proof, we recall that the bound from :numref:`Example %s <dvd_bd_1>` is in Lean as
``Nat.le_of_dvd``, and the bound from :numref:`Example %s <dvd_bd_2>` is in Lean as
``Nat.pos_of_dvd_of_pos``.

.. code-block:: lean

   example {n : ℕ} (hn : ∀ m, n ∣ m) : n = 1 := by
     have h1 : n ∣ 1 := by apply hn
     have h2 : 0 < 1 := by numbers
     apply le_antisymm
     · apply Nat.le_of_dvd h2 h1
     · apply Nat.pos_of_dvd_of_pos h1 h2

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`a` and :math:`b` be real numbers and suppose that every real number :math:`x` is
   either at least :math:`a` or at most :math:`b`. Show that :math:`a \le b`.

.. admonition:: Solution

   Consider the real number :math:`\frac {a+b}{2}`.  It is either at least :math:`a` or at most
   :math:`b`.

   **Case 1:** :math:`\frac {a+b}{2} \geq a`. Then

   .. math::

      b &= 2 \left(\frac{a + b} {2}\right) - a\\
      &\geq 2 \cdot a - a \\
      & = a.

   **Case 2:** :math:`\frac {a+b}{2} \leq b`.  Then

   .. math::

      a &= 2 \left(\frac{a + b} {2}\right) - b\\
      &\leq 2 \cdot b - b \\
      & = b.

.. code-block:: lean

   example {a b : ℝ} (h : ∀ x, x ≥ a ∨ x ≤ b) : a ≤ b := by
     sorry

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`a` be a real number whose square is at most 2, and which is greater than or equal to
   any real number whose square is at most 2. [#]_ Let :math:`b` be another real number with the same
   two properties.  Prove that :math:`a=b`.

Consider the hypothesis in this problem that

   :math:`a` is greater than or equal to any real number whose square is at most 2.

Implicitly, there is a universal quantification ("any real number"), and also an *implication*,
so a more pedantic version of this hypothesis would be

   for all real numbers :math:`y`, if :math:`y^2\le 2` then :math:`y\le a`.

We can specialize such a hypothesis to any particular choice of :math:`y` for which the
*antecedent* :math:`y^2\le 2` is true.

.. admonition:: Solution

   Since :math:`a^2\le 2`, and :math:`b` is greater than or equal to any real number whose square is
   at most 2, :math:`a \le b`.

   Since :math:`b^2\le 2`, and :math:`a` is greater than or equal to any real number whose square is
   at most 2, :math:`b \le a`.

   Therefore :math:`a=b`.

In Lean, an implication is expressed using the symbol ``→``.  The tactic ``apply`` works for
hypotheses featuring implications.  In the proof below, the goal state before ``apply hb2`` is

.. code-block:: text

   a b: ℝ
   ha1 : a ^ 2 ≤ 2
   hb1 : b ^ 2 ≤ 2
   ha2 : ∀ (y : ℝ), y ^ 2 ≤ 2 → y ≤ a
   hb2 : ∀ (y : ℝ), y ^ 2 ≤ 2 → y ≤ b
   ⊢ a ≤ b

and the goal state after it is

.. code-block:: text

   a b : ℝ
   ha1 : a ^ 2 ≤ 2
   hb1 : b ^ 2 ≤ 2
   ha2 : ∀ (y : ℝ), y ^ 2 ≤ 2 → y ≤ a
   hb2 : ∀ (y : ℝ), y ^ 2 ≤ 2 → y ≤ b
   ⊢ a ^ 2 ≤ 2

The hypothesis ``∀ (y : ℝ), y ^ 2 ≤ 2 → y ≤ b`` has been applied to the goal ``a ≤ b``, leaving
the hopefully-easier goal ``a ^ 2 ≤ 2``: proving the antecedent of the implication.

Fill in the second part of the proof.

.. code-block:: lean

   example {a b : ℝ} (ha1 : a ^ 2 ≤ 2) (hb1 : b ^ 2 ≤ 2) (ha2 : ∀ y, y ^ 2 ≤ 2 → y ≤ a)
       (hb2 : ∀ y, y ^ 2 ≤ 2 → y ≤ b) :
       a = b := by
     apply le_antisymm
     · apply hb2
       apply ha1
     · sorry

Example
~~~~~~~

.. admonition:: Problem

   Show that there exists a real number :math:`b` such that for every real number :math:`x`,
   it is true that :math:`b \le x^2-2x`.

Notice that in this problem a universally quantified statement appears in the goal:
"for every real number :math:`x`, ...."

.. admonition:: Solution

   We show that -1 has this property.  Indeed, let :math:`x` be a real number; then

   .. math::

      -1 &\le -1 + (x-1)^2 \\
      &=x^2-2x.

We solve the problem by formally introducing a particular, arbitrary real number :math:`x` ("let
:math:`x` be a real number") and proving the desired statement for that :math:`x`.  In Lean this
argument is performed by the tactic ``intro``.  Before the use of this tactic, the goal state is

.. code-block:: text

   ⊢ ∀ (x : ℝ), -1 ≤ x ^ 2 - 2 * x

After the use of this tactic, the goal state is

.. code-block:: text

   x : ℝ
   ⊢ -1 ≤ x ^ 2 - 2 * x

.. code-block:: lean

   example : ∃ b : ℝ, ∀ x : ℝ, b ≤ x ^ 2 - 2 * x := by
     use -1
     intro x
     calc
       -1 ≤ -1 + (x - 1) ^ 2 := by extra
       _ = x ^ 2 - 2 * x := by ring

Example
~~~~~~~

.. admonition:: Problem

   Show that there exists a real number :math:`c` such that for all real numbers :math:`x` and
   :math:`y`, if :math:`x^2+y^2\le 4`, then :math:`x+y\geq c`.

Here the goal contains universal quantification over :math:`x` and :math:`y`, as well as an
implication: "if :math:`x^2+y^2\le 4`, then ...."  In solving the problem, we formally introduce
the variables :math:`x` and :math:`y` and also the hypothesis :math:`x^2+y^2\le 4` which they are
assumed to satisfy:

.. admonition:: Solution

   We show that -3 has this property.  Indeed, let :math:`x` and :math:`y` be real numbers and
   suppose that :math:`x^2+y^2\le 4`.  Then

   .. math::

      (x + y) ^ 2 &\le (x + y) ^ 2 + (x - y) ^ 2 \\
      &= 2 (x ^ 2 + y ^ 2) \\
      &\le 2 \cdot 4 \\
      &\le 3 ^ 2.

   So :math:`x + y \geq -3` (and also :math:`x + y \leq 3`).

In Lean, the introduction of both the variables :math:`x` and :math:`y` and the hypothesis
:math:`x^2+y^2\le 4` is done using the ``intro`` tactic.  To deduce from
:math:`(x + y) ^ 2 \le 3 ^ 2` that :math:`-3 \le x + y` and :math:`x + y \le 3`, you will need to use
the lemma

.. code-block:: lean

   lemma abs_le_of_sq_le_sq' (h : x ^ 2 ≤ y ^ 2) (hy : 0 ≤ y) : -y ≤ x ∧ x ≤ y :=

which we previously saw in :numref:`Example %s <abs_le_of_sq_le_sq>`.

.. code-block:: lean

   example : ∃ c : ℝ, ∀ x y, x ^ 2 + y ^ 2 ≤ 4 → x + y ≥ c := by
     sorry

Example
~~~~~~~

.. admonition:: Definition

   A property is true *for all sufficiently large integers* :math:`n`, if there exists an integer
   :math:`N`, such that that property is true for all integers :math:`n\geq N`.

Likewise for rational numbers, real numbers, ....

.. admonition:: Problem

   Show that for all sufficiently large integers :math:`n`, it is true that
   :math:`n ^ 3 \ge 4n ^ 2 + 7`.

In the solution that follows, "For all :math:`n\geq 5`" is a shorter way of expressing, "Let
:math:`n` be an integer and suppose that :math:`n\geq 5`".

.. admonition:: Solution

   For all :math:`n\geq 5`,

   .. math::

      n ^ 3 &= n \cdot n ^ 2 \\
      &\geq 5 n ^ 2 \\
      & = 4 n ^ 2 + n ^ 2\\
      & \geq 4 n ^ 2 + 5 ^ 2 \\
      & = 4 n ^ 2 + 7 + 18 \\
      & \ge 4 n ^ 2 + 7.

I have provided the notation ``forall_sufficiently_large`` to express this and similar problems in
Lean.

.. code-block:: lean

   example : forall_sufficiently_large n : ℤ, n ^ 3 ≥ 4 * n ^ 2 + 7 := by
     dsimp
     use 5
     intro n hn
     calc
       n ^ 3 = n * n ^ 2 := by ring
       _ ≥ 5 * n ^ 2 := by rel [hn]
       _ = 4 * n ^ 2 + n ^ 2 := by ring
       _ ≥ 4 * n ^ 2 + 5 ^ 2 := by rel [hn]
       _ = 4 * n ^ 2 + 7 + 18 := by ring
       _ ≥ 4 * n ^ 2 + 7 := by extra

.. _prime_def:

Example
~~~~~~~

.. admonition:: Definition

   A natural number :math:`p` is *prime*, if it is at least :math:`2`, and the only factors
   of :math:`p` are :math:`1` and :math:`p`.

.. code-block:: lean

   def Prime (p : ℕ) : Prop :=
     2 ≤ p ∧ ∀ m : ℕ, m ∣ p → m = 1 ∨ m = p

.. admonition:: Problem

   Show that 2 is prime.

.. admonition:: Solution

   Clearly :math:`2 \le 2`.  Let :math:`m` be a factor of :math:`2`.  Since :math:`2` is positive,
   by the size bounds on factors discussed in :numref:`Example %s <dvd_bd_1>` and
   :numref:`Example %s <dvd_bd_2>`, we have that :math:`m \le 2` and :math:`1 \le m`.  The only
   natural numbers :math:`m` satisfying :math:`m \le 2` and :math:`1 \le m` are :math:`1` and
   :math:`2`, so as required :math:`m=1` or :math:`m=2`.

One new technique used in this solution is to observe from numeric bounds on a natural number (like
:math:`m \le 2` and :math:`1 \le m` here) that there are finitely many possibilities (here,
:math:`m=1` or :math:`m=2`.)  In Lean, we use the tactic ``interval_cases`` for this kind of
argument.  It also works for integers, but it doesn't work for rational numbers or real numbers --
why?

.. code-block:: lean

   example : Prime 2 := by
     constructor
     · numbers -- show `2 ≤ 2`
     intro m hmp
     have hp : 0 < 2 := by numbers
     have hmp_le : m ≤ 2 := Nat.le_of_dvd hp hmp
     have h1m : 1 ≤ m := Nat.pos_of_dvd_of_pos hmp hp
     interval_cases m
     · left
       numbers -- show `1 = 1`
     · right
       numbers -- show `2 = 2`

This lemma is available for future use in Lean under the name ``prime_two``.

.. _not_prime:

Example
~~~~~~~

You might be wondering how to prove that a natural number :math:`p` is *not* prime.  The idea is to
show that it can be expressed as a nontrivial product.

.. admonition:: Problem

   Show that 6 is not prime.

.. admonition:: Solution

   :math:`6=2\cdot 3`, so :math:`2 \mid 6`.  But :math:`2 \ne 1` and :math:`2 \ne 6`.

We will prove this test carefully in :numref:`Example %s <not_prime_proof>`.  For now, feel free to
use it.  In Lean the lemma name is ``not_prime``.

.. code-block:: lean

   example : ¬ Prime 6 := by
     apply not_prime 2 3
     · numbers -- show `2 ≠ 1`
     · numbers -- show `2 ≠ 6`
     · numbers -- show `6 = 2 * 3`

Exercises
~~~~~~~~~

1. Let :math:`a` be a rational number and suppose that for all rational numbers :math:`b`,
   :math:`a\ge -3+4b-b^2`.  Show that :math:`a\ge 1`.

   .. code-block:: lean

      example {a : ℚ} (h : ∀ b : ℚ, a ≥ -3 + 4 * b - b ^ 2) : a ≥ 1 :=
        sorry

2. Let :math:`n` be an integer and suppose that every integer :math:`m` between 1 and 5 is a
   factor of :math:`n`. Show that 15 is a factor of :math:`n`.  (You may need to review
   :numref:`Section %s <bezout>`.)

   .. code-block:: lean

      example {n : ℤ} (hn : ∀ m, 1 ≤ m → m ≤ 5 → m ∣ n) : 15 ∣ n := by
        sorry

3. Show that there exists a natural number :math:`n` such that every natural number :math:`m` is at
   least :math:`n`.

   .. code-block:: lean

      example : ∃ n : ℕ, ∀ m : ℕ, n ≤ m := by
        sorry

4. Show that there exists a real number :math:`a`, such that for all real numbers :math:`b`, there
   exists a real number :math:`c`, such that :math:`a + b < c`.

   .. code-block:: lean

      example : ∃ a : ℝ, ∀ b : ℝ, ∃ c : ℝ, a + b < c := by
        sorry

5. Show that for all sufficiently large real numbers :math:`x`,
   :math:`x ^ 3 + 3 x \ge 7 x ^ 2 + 12`.

   .. code-block:: lean

      example : forall_sufficiently_large x : ℝ, x ^ 3 + 3 * x ≥ 7 * x ^ 2 + 12 := by
        sorry

6. Show that 45 is not prime.

   You may use the Lean lemma ``not_prime``, as in :numref:`Example %s <not_prime>`.

   .. code-block:: lean

      example : ¬(Prime 45) := by
        sorry

.. rubric:: Footnotes

.. [#] That is, :math:`a` is *maximal in the set of real numbers whose square is at most 2.*
