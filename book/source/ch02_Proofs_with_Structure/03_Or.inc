.. _or:

"Or" and proof by cases
-----------------------

Example
~~~~~~~

In mathematics, the word "or" (denoted :math:`\lor` as a logical symbol) can connect two
statements. For example, here is a problem in which the hypothesis is an "or"-statement.

.. admonition:: Problem

   Let :math:`x` and :math:`y` be real numbers and suppose that either :math:`x=1` or
   :math:`y=-1`.  Show that :math:`xy+x=y + 1`.

The hypothesis

   :math:`x=1` or :math:`y=-1`

tells us that at least one of the alternatives :math:`x=1`, :math:`y=-1` must occur (and possibly
both, but this needs no special consideration).  So a solution to this problem simply involves
considering these two alternatives in turn.  This is called a *proof by cases*.

.. admonition:: Solution

   If :math:`x=1`, then

   .. math::

      xy+x&=1\cdot y+1\\
      &= y+1,

   and if :math:`y=-1` then

   .. math::

      xy+x&=x\cdot -1+x\\
      &=-1+1\\
      &=y+1.

In Lean, an "or"-statement is represented using the logical symbol ``∨``.  At the start of
this problem, the infoview displays one task, with ``h`` as the "or"-statement hypothesis, and the
goal as proving that :math:`xy+x=y + 1`.

.. code-block:: text

   x y : ℝ
   h : x = 1 ∨ y = -1
   ⊢ x * y + x = y + 1

To consider in turn the two cases represented by an "or"-statement, we use the tactic ``obtain``.
After applying this tactic, the infoview now displays two simpler tasks.  The goal in each task is
still to prove that :math:`xy+x=y + 1`, but the hypothesis has changed: to the left alternative,
``x = 1``, in the first task, and to the right alternative, ``y = -1``, in the second task.

.. code-block:: text

   x y : ℝ
   hx : x = 1
   ⊢ x * y + x = y + 1

   x y : ℝ
   hy : y = -1
   ⊢ x * y + x = y + 1

We can then solve these simpler tasks one by one, giving a calculational proof of each.

.. code-block:: lean

   example {x y : ℝ} (h : x = 1 ∨ y = -1) : x * y + x = y + 1 := by
     obtain hx | hy := h
     calc
       x * y + x = 1 * y + 1 := by rw [hx]
       _ = y + 1 := by ring
     calc
       x * y + x = x * -1 + x := by rw [hy]
       _ = -1 + 1 := by ring
       _ = y + 1 := by rw [hy]

.. _sq_ne_two:

Example
~~~~~~~

More commonly, you will give a proof by cases for a problem in which there is no hypothesis
directly structured as an "or"-statement. Instead, you will create such a hypothesis yourself, by
setting up and proving an intermediate statement which is an "or"-statement.

.. admonition:: Problem

   Let :math:`n` be any natural number.  Show that :math:`n ^ 2 \ne 2`.

In this problem, we will case-split on the "or"-statement

   :math:`n \le 1` or :math:`2 \le n`.

On paper this can be stated without a proof, although really it comes as the application of a lemma
about the natural numbers:  in general, either :math:`n` is less than or equal to one natural
number or it's greater than or equal to the next one.  The solution to the problem is easy after
this case-split.

.. admonition:: Solution

   We consider separately the cases :math:`n \le 1` and :math:`2 \le n`.

   **Case 1** (:math:`n \le 1`):  It suffices to prove that :math:`n ^ 2 < 2`.  Indeed,

   .. math::

      n ^ 2 & \le 1 ^ 2\\
      &<2.

   **Case 2** (:math:`2 \le n`):  It suffices to prove that :math:`n ^ 2 > 2`.  Indeed,

   .. math::

      2 &< 2 ^ 2\\
      & \le n ^ 2.

In Lean, we set up this "or"-statement explicitly as an intermediate fact, the application of a
lemma,

.. code-block:: lean

   lemma le_or_succ_le (a b : ℕ) : a ≤ b ∨ b + 1 ≤ a :=

We have not previously invoked lemmas in this way.  The syntax uses ``have``,

.. code-block:: lean

   have hn := le_or_succ_le n 1

and after this line of code, the infoview displays the or-statement we want:

.. code-block:: text

   hn : n ≤ 1 ∨ 2 ≤ n

After establishing the intermediate fact, we case-split on that fact, and are left with two tasks
corresponding to the two cases:

.. code-block:: text

   n : ℕ
   hn : n ≤ 1
   ⊢ n ^ 2 ≠ 2

   n : ℕ
   hn : 2 ≤ n
   ⊢ n ^ 2 ≠ 2

Exercise:  The first case has been written up in Lean.  Fill in the details of the second case.

.. code-block:: lean

   example {n : ℕ} : n ^ 2 ≠ 2 := by
     have hn := le_or_succ_le n 1
     obtain hn | hn := hn
     apply ne_of_lt
     calc
       n ^ 2 ≤ 1 ^ 2 := by rel [hn]
       _ < 2 := by numbers
     sorry

Example
~~~~~~~

So far we have discussed how to deal with an "or"-statement appearing in a hypothesis.  Let us turn
to how to deal with an "or"-statement appearing in a goal.  This is quite easy:  you have to prove
one or the other of the alternatives in the "or"-statement, so just announce which one you expect
to work, and then prove it.

.. admonition:: Problem

   Let :math:`x` be a real number for which :math:`2x+1=5`.  Show that either :math:`x=1` or
   :math:`x=2`.

.. admonition:: Solution

   We will show :math:`x=2`.  Indeed,

   .. math::

      x &=\frac{(2x+1)-1}{2}\\
      &=\frac{5-1}{2}\\
      &=2.

In Lean, use the tactic ``right`` to announce you will be proving the right alternative of the goal
(or ``left`` for the left one).  This changes the goal displayed in the infoview: from

.. code-block:: text

   ⊢ x = 1 ∨ x = 2

before the tactic application to

.. code-block:: text

   ⊢ x = 2

afterwards.

.. code-block:: lean

   example {x : ℝ} (hx : 2 * x + 1 = 5) : x = 1 ∨ x = 2 := by
     right
     calc
       x = (2 * x + 1 - 1) / 2 := by ring
       _ = (5 - 1) / 2 := by rw [hx]
       _ = 2 := by numbers

.. _solve_quadratic:

Example
~~~~~~~

Let's do an example which features both these styles of logical reasoning.
We solve a quadratic equation; this is a classic situation where the result has an "or" in it.
We will get to use the following lemma: if the
product of two numbers is zero, then one of them is zero.

.. admonition:: Problem

   Let :math:`x` be a real number for which :math:`x^2-3x+2=0`.  Show that either :math:`x=1` or
   :math:`x=2`.

.. admonition:: Solution

   We have that

   .. math::

      (x-1)(x-2) &= x ^ 2 - 3x+2\\
      &=0.

   So either :math:`x-1=0` or :math:`x-2=0`.

   If :math:`x-1=0`, then :math:`x=1`.

   If :math:`x-2=0`, then :math:`x=2`.

In this solution, the case division argument is written a little more casually than in previous
examples.  The phrases "If :math:`x-1=0`" and "If :math:`x-2=0`" silently introduce the two cases,
and it is left to the reader to observe that :math:`x=1` is the left alternative of
":math:`x=1` or :math:`x=2`", which finishes the problem (similarly for the second case).

I have done the first part of the Lean argument: writing up the calculation which establishes that
:math:`(x-1)(x-2)=0`, then calling on the lemma ``eq_zero_or_eq_zero_of_mul_eq_zero`` to turn this
into an "or" hypothesis.  The goal state now looks like this, with both an "or" hypothesis and an
"or" goal.

.. code-block:: lean

   x : ℝ
   hx : x ^ 2 - 3 * x + 2 = 0
   h1 : (x - 1) * (x - 2) = 0
   h2 : x - 1 = 0 ∨ x - 2 = 0
   ⊢ x = 1 ∨ x = 2

Exercise: Fill in the rest of the Lean version of the argument.

.. code-block:: lean

   example {x : ℝ} (hx : x ^ 2 - 3 * x + 2 = 0) : x = 1 ∨ x = 2 := by
     have h1 :=
       calc
       (x - 1) * (x - 2) = x ^ 2 - 3 * x + 2 := by ring
       _ = 0 := by rw [hx]
     have h2 := eq_zero_or_eq_zero_of_mul_eq_zero h1
     sorry

.. _int_sq_ne_two:

Example
~~~~~~~

In :numref:`Example %s <sq_ne_two>` we showed that no natural number squares to 2.  It is also
true that no integer squares to 2, but since order laws are more complicated when negative numbers
are involved, the proof is more complicated, requiring cases within cases.

.. admonition:: Problem

   Let :math:`n` be any integer.  Show that :math:`n ^ 2 \ne 2`.

.. admonition:: Solution

   We consider separately the cases :math:`n \le 0` and :math:`1 \le n`.

   **Case 1** (:math:`n \le 0`):  In this case we have :math:`0 \le -n`.
   We consider separately the cases :math:`-n \le 1` and :math:`2 \le -n`.

   **Case 1(i)** (:math:`-n \le 1`):  It suffices to prove that :math:`n ^ 2 < 2`.  Indeed,

   .. math::

      n ^ 2 &= (-n) ^ 2\\
      & \le 1 ^ 2\\
      &<2.

   **Case 1(ii)** (:math:`2 \le -n`):  It suffices to prove that :math:`n ^ 2 > 2`.  Indeed,

   .. math::

      2 &< 2 ^ 2\\
      &\le (-n) ^ 2\\
      & = n ^ 2.

   **Case 2** (:math:`1 \le n`):  We consider separately the cases :math:`n \le 1` and :math:`2 \le n`.

   **Case 2(i)** (:math:`n \le 1`):  It suffices to prove that :math:`n ^ 2 < 2`.  Indeed,

   .. math::

      n ^ 2 & \le 1 ^ 2\\
      &<2.

   **Case 2(ii)** (:math:`2 \le n`):  It suffices to prove that :math:`n ^ 2 > 2`.  Indeed,

   .. math::

      2 &< 2 ^ 2\\
      & \le n ^ 2.

When a proof becomes this complicated, you may find it helpful to mark the start of each new
sub-proof with the symbol ``·``, as follows.

.. code-block:: lean

   example {n : ℤ} : n ^ 2 ≠ 2 := by
     have hn0 := le_or_succ_le n 0
     obtain hn0 | hn0 := hn0
     · have : 0 ≤ -n := by addarith [hn0]
       have hn := le_or_succ_le (-n) 1
       obtain hn | hn := hn
       · apply ne_of_lt
         calc
           n ^ 2 = (-n) ^ 2 := by ring
           _ ≤ 1 ^ 2 := by rel [hn]
           _ < 2 := by numbers
       · apply ne_of_gt
         calc
           (2:ℤ) < 2 ^ 2 := by numbers
           _ ≤ (-n) ^ 2 := by rel [hn]
           _ = n ^ 2 := by ring
     · have hn := le_or_succ_le n 1
       obtain hn | hn := hn
       · apply ne_of_lt
         calc
           n ^ 2 ≤ 1 ^ 2 := by rel [hn]
           _ < 2 := by numbers
       · apply ne_of_gt
         calc
           (2:ℤ) < 2 ^ 2 := by numbers
           _ ≤ n ^ 2 := by rel [hn]

We record this theorem for future use under the name ``sq_ne_two``.

Exercises
~~~~~~~~~

1. Let :math:`x` be a rational number and suppose that :math:`x=4` or :math:`x=-4`.  Show that
   :math:`x^2+1=17`.

   .. code-block:: lean

      example {x : ℚ} (h : x = 4 ∨ x = -4) : x ^ 2 + 1 = 17 := by
        sorry

2. Let :math:`x` be a real number and suppose that either :math:`x=1` or
   :math:`x=2`.  Show that :math:`x^2-3x+2=0`.

   .. code-block:: lean

      example {x : ℝ} (h : x = 1 ∨ x = 2) : x ^ 2 - 3 * x + 2 = 0 := by
        sorry

3. Let :math:`t` be a rational number and suppose that :math:`t=-2` or :math:`t=3`.  Show that
   :math:`t^2-t-6=0`.

   .. code-block:: lean

      example {t : ℚ} (h : t = -2 ∨ t = 3) : t ^ 2 - t - 6 = 0 := by
        sorry

4. Let :math:`x` and :math:`y` be real numbers and suppose that :math:`x=2` or :math:`y=-2`.  Show
   that :math:`x^2+2x=2y+4`.

   .. code-block:: lean

      example {x y : ℝ} (h : x = 2 ∨ y = -2) : x * y + 2 * x = 2 * y + 4 := by
        sorry

5. Let :math:`s` and :math:`t` be rational numbers for which :math:`s = 3 - t`.
   Show that either :math:`s + t = 3` or :math:`s + t = 5`.

   .. code-block:: lean

      example {s t : ℚ} (h : s = 3 - t) : s + t = 3 ∨ s + t = 5 := by
        sorry

6. Let :math:`a` and :math:`b` be rational numbers for which :math:`a + 2b < 0`.
   Show that either :math:`b < a / 2` or :math:`b < -a/2`.

   .. code-block:: lean

      example {a b : ℚ} (h : a + 2 * b < 0) : b < a / 2 ∨ b < - a / 2 := by
        sorry

7. Let :math:`x` and :math:`y` be real numbers for which :math:`y = 2x+1`.
   Show that either :math:`x<y/2` or :math:`x>y/2`.

   .. code-block:: lean

      example {x y : ℝ} (h : y = 2 * x + 1) : x < y / 2 ∨ x > y / 2 := by
        sorry

8. Let :math:`x` be a real number for which :math:`x^2+2x-3=0`.  Show that either :math:`x=-3` or
   :math:`x=1`.

   You will probably use the same lemma as in :numref:`Example %s <solve_quadratic>`.

   .. code-block:: lean

      example {x : ℝ} (hx : x ^ 2 + 2 * x - 3 = 0) : x = -3 ∨ x = 1 := by
        sorry

9. Let :math:`a` and :math:`b` be real numbers for which :math:`a^2+2b^2=3ab`.  Show that either
   :math:`a=b` or :math:`a=2b`.

   You will probably use the same lemma as in :numref:`Example %s <solve_quadratic>`.

   .. code-block:: lean

      example {a b : ℝ} (hab : a ^ 2 + 2 * b ^ 2 = 3 * a * b) : a = b ∨ a = 2 * b := by
        sorry

10. Let :math:`t` be a real number for which :math:`t^3=t^2`.  Show that either
    :math:`t=1` or :math:`t=0`.

    You will probably use the same lemma as in :numref:`Example %s <solve_quadratic>`, as well as
    the ``cancel`` tactic.

    .. code-block:: lean

       example {t : ℝ} (ht : t ^ 3 = t ^ 2) : t = 1 ∨ t = 0 := by
         sorry

11. Let :math:`n` be any natural number.  Show that :math:`n ^ 2 \ne 7`.

    You will probably use the same lemma as in :numref:`Example %s <sq_ne_two>`.

    .. code-block:: lean

       example {n : ℕ} : n ^ 2 ≠ 7 := by
         sorry

12. Let :math:`x` be any integer.  Show that :math:`2x \ne 3`.

    You will probably use the same lemma as in :numref:`Example %s <sq_ne_two>`.

    .. code-block:: lean

       example {x : ℤ} : 2 * x ≠ 3 := by
         sorry

13. Let :math:`t` be any integer.  Show that :math:`5t \ne 18`.

    You will probably use the same lemma as in :numref:`Example %s <sq_ne_two>`.

    .. code-block:: lean

       example {t : ℤ} : 5 * t ≠ 18 := by
         sorry

14. Let :math:`m` be any natural number.  Show that :math:`m ^ 2 +4m\ne 46`.

    You will probably use the same lemma as in :numref:`Example %s <sq_ne_two>`.

    .. code-block:: lean

       example {m : ℕ} : m ^ 2 + 4 * m ≠ 46 := by
         sorry
